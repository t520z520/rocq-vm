(** * Source replay for SD: commit a RAM low word, then trap on SIG PMP denial *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry
  MemComposition ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStorePmpFaultRound.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists (raw : bv 32) fetch_txns tlb ic second pa_low walk_low walk_high tlb_mid tlb_data,
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccStore in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store W8 imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let low_bytes := firstn 4 (word_to_le_bytes W8 (read_xreg h src)) in
    let ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa_low tlb_mid) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
    translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
      (TransOk scalar_board_sig_version_write_pa_focused tlb_data) /\
    pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore = false /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high ram_after ram_after /\
    (forall addr byte, ic !! addr = Some byte ->
      bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + 4 <= bv_unsigned addr).

Definition scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_case sys h ->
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
  assert (Honce : macro_ticks_once i).
  { unfold macro_ticks_once. intros waiting0. rewrite Htick. reflexivity. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Honce Hrun) as Hfixed.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & second & pa_low
    & walk_low & walk_high & tlb_mid & tlb_data & Hfetch & Hbus & Hopcode
    & Hmisaligned & Hactive_translation & Hplan & Hlow & Hallow_low & Hrange_low
    & Hhigh & Hdeny_high & Hwalk_low & Hwalk_high & Hdisjoint).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hexact Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  assert (Hfetch_ok : Forall scalar_ram_load_store_success fetch_txns).
  { eapply scalar_exact_board_fetch_trace_success; eassumption. }
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store W8 imm rs src) (decode32 (encode_store W8 imm rs src)) tlb ic)
      (ST.F_Base (encode_store W8 imm rs src)) tlb fetched t_fetch).
  { pose proof Hmatching as Hmatching_encoded. rewrite Hopcode in Hmatching_encoded. exact Hmatching_encoded. }
  destruct (scalar_exact_board_translated_ram_low_sig_high_store_pmp_fault_from_fetch
    sys h s (input_step_no i) imm rs src tlb ic pa_low tlb_data fetch_txns
    walk_low walk_high second tlb_mid fetched t_fetch
    Hexact Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hmisaligned Hactive_translation Hplan Hlow Hallow_low Hrange_low Hhigh Hdeny_high
    Hwalk_low Hwalk_high Hcoherent Hdisjoint Hepc Hsd (fun _ => Hstatus_bits)
    (Hvec (exception_code ExcStoreAccessFault)))
    as (expected & expected_trace & Hprojection & Hlabel & Hcanonical & Hobserved & Hclock
      & Hnext & Hcontrols & Hcache).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst final trace.
  set (fault := fst second).
  set (low_bytes := firstn 4 (word_to_le_bytes W8 (read_xreg h src))).
  set (ram_mid := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (written := scalar_source_board_ram sys ram_mid).
  set (data_trace := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high).
  set (code := exception_code ExcStoreAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code fault).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys ram_mid)).
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap expected).
  { split; [|eapply scalar_board_machine_pmm_disabled_of_controls; eassumption].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hsilent _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hsilent).
    - exact (conj Hcache Hnext). }
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault) (fetch_txns ++ data_trace)).
  split.
  - change (final_mem = mkSailPhysicalMemory (sys_rom sys) ram_mid). exact Hmemory.
  - split; [exact Hnext_boundary|].
    split.
    + split; [right; exists written; exact Hlabel|].
      destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit, Hwaiting.
Qed.

Theorem scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_input
      initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_ram_low_sig_high_store_pmp_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace Hboundary Hexit Htick
    (Hadmit sys h eq_refl Hboundary) Hrun).
Qed.
