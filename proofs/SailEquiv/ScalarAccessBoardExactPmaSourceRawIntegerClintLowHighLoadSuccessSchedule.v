(** * A raw LD reads a low CLINT word followed by a RAM, ROM, SIG, or CLINT word. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry MemComposition
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessPointerMask RamChunks
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighSuccessRoute
  ScalarAccessBoardExactPmaTranslatedClintClintFldBody
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_clint_low_high_load_success_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic signed pa pa_high tlb_mid tlb_data walk_low walk_high second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load W8 signed imm rs rd /\
    (W8 = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) /\
    scalar_uniform_width pa 4%nat = W4 /\
    scalar_clint_window pa 4 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
    ((pa_high = scalar_sig_version_load_pa /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
     (pa_high = scalar_boot_rom_load_pa /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
     (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high 4 pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true) \/
     (scalar_clint_window pa_high 4 /\ ~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true)) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_integer_clint_low_high_load_success_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_clint_low_high_load_success_case sys h.

Theorem scalar_exact_board_source_raw_integer_clint_low_high_load_success_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_clint_low_high_load_success_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & signed & pa & pa_high & tlb_mid & tlb_data
    & walk_low & walk_high & second & Hfetch & Hbus & Hopcode & Hwidth
    & Halign & Hactive & Hplan & Htranslate & Hchunk & Hwindow & Haccept & Hallow
    & Hhigh & Hclass & Hwalk_low & Hwalk_high).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_load W8 signed imm rs rd) (decode32 (encode_load W8 signed imm rs rd)) tlb ic)
      (ST.F_Base (encode_load W8 signed imm rs rd)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Hmask.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Htranslate Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hhigh Hwalk_high) as Hroute_high.
  set (entry := set_icache (set_tlb h tlb) ic).
  assert (Hsetup : exists result,
    scalar_exact_board_translated_range_pair_body sys entry W8 imm rs tlb_data result).
  { destruct Hclass as [Hsig | [Hrom | [Hram | (Hwindow_high & Haccept_high & Hallow_high)]]].
    4: { eexists.
         exact (scalar_exact_board_clint_translated_split_load_success_body
           entry sys imm rs pa pa_high second walk_low walk_high tlb_mid tlb_data
           Halign Hactive Hplan Htranslate Hchunk Hwindow Haccept Hallow Hhigh
           Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hroute_low Hroute_high
           Hpaging Hsatp Hstatus Hpmp). }
    all: eexists; unshelve eapply (scalar_exact_board_clint_translated_first_load_high_success_route_body
      entry sys imm rs pa pa_high second walk_low walk_high tlb_mid tlb_data
      Halign Hactive Hplan Htranslate Hchunk Hwindow Haccept Hallow Hhigh _
      Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp).
    - left. exact Hsig.
    - right. left. exact Hrom.
    - destruct Hram as [Hpermit Hrange].
      right. right. exact (conj Hpermit (conj Hrange Hsingle)). }
  destruct Hsetup as (result & Hbody).
  destruct (scalar_exact_board_translated_range_pair_load_from_fetch
    sys h s (input_step_no i) W8 signed imm rs rd tlb ic tlb_data fetch_txns fetched t_fetch result
    Hwidth Hboundary Hwait Hnone Hencoded Hcoherent Hmask Hbody)
    as (bytes & data_trace & devices & paired_final & paired_trace & Hresult & Hprojection &
        Hlabel & Hpaired & Hobserves & Hclock & Hexact & Hcache & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final trace.
  set (value := if signed then le_bytes_to_sext64 W8 bytes else le_bytes_to_word64 bytes).
  set (retired := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb_data) ic)
    rd value) (bv_add_Z (hart_pc h) 4)) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data_trace)).
  split; [exact Hmem|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM)].
    split.
    + eapply rt_trans; [exact Hreach|].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
    + exact (conj Hcache Hexact).
  - split; [split; [right; exists sys; exact Hlabel|exact Hpath]|now rewrite Hexit].
Qed.

Theorem scalar_exact_board_source_raw_integer_clint_low_high_load_success_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_clint_low_high_load_success_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_clint_low_high_load_success_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
