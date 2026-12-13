(** * Source-labelled integer W8 load with a RAM/ROM low word and SIG high word *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MacroSchedule MemComposition ICacheBoundary ScalarAccessPointerMask ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigSuccessBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedWordPairLoadRound ScalarAccessSourceBoardMacro.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_bus tlb ic signed imm rs rd from_rom second pa_low mid_tlb final_tlb walk_low walk_high,
    raw = encode_load W8 signed imm rs rd /\ signed = true /\
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_bus (sys_ram sys) (sys_ram sys) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high
      (TransOk scalar_sig_version_load_pa final_tlb) /\
    pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_case sys h.

Theorem scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_bus & tlb & ic & signed & imm & rs & rd &
    from_rom & second & pa_low & mid_tlb & final_tlb & walk_low & walk_high & Hopcode & Hsigned &
    Hfetch & Hfetch_bus & Hmis & Hplan & Hactive & Hlow & Hhigh & Hallow & Hwalk_low & Hwalk_high).
  destruct Hwalk_high as (Hbus_low & Hbus_high).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_bus raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  rewrite Hopcode in Hmatch.
  assert (Heffective_pmm : scalar_pmm_disabled s
      (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact HpmmM. }
  pose proof (scalar_exact_boundary_single_hart 0x80000000 sys h s Hboundary) as Hsingle.
  set (entry := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb mid_tlb
    _ pa_low AccLoad walk_low sys Hsingle Hlow Hbus_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) mid_tlb final_tlb
    (fst second) scalar_sig_version_load_pa AccLoad walk_high sys Hsingle Hallow Hbus_high) as Hroute_high.
  pose proof (scalar_exact_board_translated_memory_low_high_sig_success_body
    from_rom entry sys imm rs pa_low second walk_low walk_high mid_tlb final_tlb
    Hmis Hactive Hplan Hlow Hhigh Hallow Hwalk_low Hsingle Hbus_low Hbus_high
    Hroute_low Hroute_high Hpaging Hsatp Hstatus Hpmp) as Hbody.
  destruct (scalar_exact_board_translated_word_pair_load_from_fetch sys h s
    (input_step_no i) signed imm rs rd tlb ic final_tlb fetch_bus fetched t_fetch _
    (fun _ => Hsigned) Hboundary Hwait Hnone Hmatch Hcoherent Heffective_pmm Hbody)
    as (bytes & data_trace & devices & paired_final & paired_trace &
      Hresult & Hprojection & Hlabel & Hpaired & Hobserved & Hclock &
      Hnext & Hcoherent_next & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final trace.
  set (value := if signed then le_bytes_to_sext64 W8 bytes else le_bytes_to_word64 bytes).
  set (h_final := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h final_tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys))).
  exists sys_final, h_final, (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)).
  split; [exact Hmem|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split.
    + split.
      * eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * exact (conj Hcoherent_next Hnext).
    + exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists sys. unfold h_final, value. exact Hlabel.
      * exact Hpath.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
