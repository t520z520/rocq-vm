(** * Replay a fetched SD that commits a low RAM fragment and then writes CLINT. *)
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
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaAlignedStoreReplay ScalarAccessBoardExactPmaAlignedStoreBoundaryReflect
  ScalarAccessSourceTranslationDeterminism.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreAfterRamRound
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Definition scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None /\
    exists (raw : bv 32) fetch_txns tlb ic
      second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      let rs := bv_extract 15 5 raw in
      let src := bv_extract 20 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      raw = encode_store W8 imm rs src /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let ram_after := mem_write_bytes (sys_ram sys) pa_low
        (firstn 4 (word_to_le_bytes W8 (read_xreg h src))) in
      is_aligned va W8 = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa_low tlb_mid) /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
      translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
        (TransOk pa_high tlb_data) /\
      scalar_clint_window pa_high 4 /\
      ~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high ram_after ram_after /\
      (forall addr byte, ic !! addr = Some byte ->
        bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + 4 <= bv_unsigned addr).

Definition scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_case sys h.

Theorem scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hboundary Hexit Htick Hcase Hrun.
  destruct Hcase
    as (Hwait & Hnone & raw & fetch_txns & tlb & ic
      & second & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
      & Hfetch & Hbus & Hopcode & Hmisaligned & Hactive_translation & Hplan
      & Hlow & Hallow_low & Hrange_low & Hhigh & Hclint_window & Haccept_high & Hallow_high
      & Hwalk_low & Hwalk_high & Hdisjoint).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hexact Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store W8 imm rs src) (decode32 (encode_store W8 imm rs src)) tlb ic)
      (ST.F_Base (encode_store W8 imm rs src)) tlb fetched t_fetch).
  { pose proof Hmatching as Hmatching_encoded.
    rewrite Hopcode in Hmatching_encoded. exact Hmatching_encoded. }
  destruct (scalar_exact_board_translated_ram_low_clint_high_store_from_fetch
    sys h s (input_step_no i) imm rs src tlb ic fetch_txns fetched t_fetch
    va pa_low pa_high second walk_low walk_high tlb_mid tlb_data Hexact Hwait Hnone Hencoded
    Hcoherent eq_refl Hstatus Hpaging Hsatp Heffective_pmm Hlegal Hmisaligned
    Hactive_translation Hplan Hlow Hallow_low Hrange_low Hhigh Hclint_window Haccept_high
    Hallow_high Hdisjoint Hwalk_low Hwalk_high)
    as (committed & paired_final & paired_trace & Hrom & Heffect & Hmmio & Hlabel & Hpaired
      & Houtcome & Hclock & Hnext & Hcache & Hcontrols).
  destruct Hclock as [[Hsilent _ _] _].
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (-> & -> & -> & ->).
  set (value := read_xreg h src).
  set (low_bytes := firstn 4 (word_to_le_bytes W8 value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (payload := le_bytes_to_word64 (firstn 4
    (firstn 4 (skipn 4 (word_to_le_bytes W8 value))))).
  set (txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)
    ++ walk_high ++ [(BusStore pa_high W4 payload, BusOk (Z_to_bv 64 0))]).
  set (retired := retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) [])
    (bv_add_Z (hart_pc h) 4)).
  set (sys_final := scalar_source_board_tick (scalar_source_board retired committed ram_after)).
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ txns)).
  split.
  - change (mkSailPhysicalMemory (sys_rom sys) ram_after = board_memory sys_final).
    unfold board_memory, sys_final, scalar_source_board_tick, scalar_source_board.
    cbn. now rewrite Hrom.
  - split.
    + split.
      * split.
        -- eapply rt_trans; [exact Hreach|].
           exact (scalar_exact_board_silent_steps_reachable _ _ Hsilent).
        -- exact (conj Hcache Hnext).
      * exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols Hpmm_machine).
    + split.
      * split; [right; exists committed; exact Hlabel|exact Hsilent].
      * now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_ram_low_clint_high_store_success_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hboundary Hexit Htick (Hadmit sys h eq_refl Hboundary) Hrun).
Qed.
