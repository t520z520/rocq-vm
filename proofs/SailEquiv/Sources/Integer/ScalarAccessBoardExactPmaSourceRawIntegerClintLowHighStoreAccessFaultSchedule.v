(** * A raw SD whose accepted first CLINT write precedes a rejected CLINT write. *)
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
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighWordFaultRound
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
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

Definition scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic pa tlb_mid walk_low walk_high second pa_high tlb_data,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store W8 imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) /\
    scalar_uniform_width pa 4%nat = W4 /\
    scalar_clint_window pa 4 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
    translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) /\
    scalar_clint_window pa_high 4 /\
    (pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
     scalar_clint_native_register_rejected pa_high W4) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & pa & tlb_mid
    & walk_low & walk_high & second & pa_high & tlb_data & Hfetch & Hbus & Hopcode
    & Halign & Hactive & Hplan & Htranslate & Hchunk & Hwindow & Haccept & Hallow
    & Hhigh & Hwindow_high & Hreject & Hwalk_low & Hwalk_high).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store W8 imm rs src) (decode32 (encode_store W8 imm rs src)) tlb ic)
      (ST.F_Base (encode_store W8 imm rs src)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Hmask.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_high_word_fault_from_fetch
    sys h s (input_step_no i) imm rs src tlb ic pa tlb_data fetch_txns walk_low walk_high
    second pa_high tlb_mid fetched t_fetch Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp
    Hstatus Hpmp Hmask Halign Hactive Hplan Htranslate Hchunk Hwindow Haccept Hallow Hhigh Hwindow_high Hreject
    Hwalk_low Hwalk_high Hepc Hsd (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault)))
    as (paired_final & paired_trace & _ & _ & Hlabel & Hpaired & Hobserves & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final trace.
  set (trapped := apply_trap (set_icache (set_tlb h tlb_data) ic)
    false (exception_code ExcStoreAccessFault) (fst second)).
  set (payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 (read_xreg h src))))).
  set (payload_high := le_bytes_to_word64
    (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 (read_xreg h src)))))).
  set (suffix := if pmp_check (csr_pmp cs) eff pa_high W4 AccStore
    then [(BusStore pa_high W4 payload_high, BusFault)] else []).
  set (written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys payload).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped written (sys_ram sys))).
  exists sys_final, trapped,
    (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) (fst second))
      (fetch_txns ++ (walk_low ++ (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) :: walk_high ++ suffix))).
  split; [exact Hmem|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split.
    + split.
      * eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        assert (Hic : hart_icache trapped = ic).
        { unfold trapped, apply_trap.
          match goal with
          | |- context [take_trap ?csr ?mode ?pc ?irq ?code ?addr] =>
              destruct (take_trap csr mode pc irq code addr) as [[trap_mode trap_pc] trap_csr]
          end.
          reflexivity. }
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(clear; lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM).
  - split.
    + split; [right; exists written; exact Hlabel|exact Hpath].
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_clint_low_high_store_access_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
