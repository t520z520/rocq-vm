(** * Source replay for an integer store to aligned RAM *)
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

Definition scalar_exact_board_source_raw_integer_aligned_ram_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w pa tlb_data walk,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va w = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    pmp_check (csr_pmp cs) eff pa w AccStore = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
    icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa (word_to_le_bytes w (read_xreg h src))) ic.

Definition scalar_exact_board_source_raw_integer_aligned_ram_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_aligned_ram_store_case sys h.

Theorem scalar_exact_board_source_raw_integer_aligned_ram_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_aligned_ram_store_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & pa & tlb_data & walk
    & Hfetch & Hbus & Hopcode & Halign & Htranslate & Hwalk & Hpmp_allow & Hrange & Hpost_cache).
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
      (FetchOk 4 (encode_store w imm rs src) (decode32 (encode_store w imm rs src)) tlb ic)
      (ST.F_Base (encode_store w imm rs src)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  assert (Hram_base : forall other_pa other_walk other_tlb,
    translate_addr_direct cfg cs tlb priv AccStore va other_walk (TransOk other_pa other_tlb) ->
    bus_txns_step ram_bus other_walk (sys_ram sys) (sys_ram sys) ->
    0x80000000 <= bv_unsigned other_pa).
  { intros other_pa other_walk other_tlb Hother Hother_bus.
    destruct (scalar_source_direct_translation_ram_deterministic
      (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
      walk (TransOk pa tlb_data) other_walk (TransOk other_pa other_tlb)
      Htranslate Hother Hwalk Hother_bus) as [_ Hequal].
    injection Hequal as <- _.
    unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    exact (proj1 Hrange). }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Hmask.
  destruct (scalar_exact_board_aligned_ram_store_from_fetch
    sys h s (input_step_no i) w imm rs src tlb ic pa tlb_data fetch_txns walk fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus Hpmp Hmask
    Halign Htranslate Hwalk Hpmp_allow Hrange)
    as (paired_final & paired_trace & Hlabel & Hpaired & Hobserves & Hclock & Hexact & _).
  assert (Hcontrols : scalar_board_controls_preserved s paired_final).
  { destruct (scalar_exact_board_aligned_store_boundary_reflects
      sys h s (input_step_no i) w imm rs src tlb ic fetch_txns fetched t_fetch
      false paired_final _ paired_trace Hboundary Hwait Hnone Hencoded Hpaging Hsatp Hstatus Hpmp Hmask
      Halign Hram_base Hpaired)
      as [(other_pa & other_tlb & other_walk & _ & _ & _ & _ & _ & _ & _ & _ & Hcontrols)
        | (fault_priv & context & fault_pc & executed & t_virtual & _ & Htrap)].
    - exact Hcontrols.
    - pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hpaired Hobserves Htrap) as Hconflict.
      discriminate Hconflict. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (Hwaiting & Hfinal & Hmem & Htrace).
  subst waiting final trace.
  set (bytes := word_to_le_bytes w (read_xreg h src)).
  set (retired := set_sbuf (retire_to (set_icache (set_tlb h tlb_data) ic)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys_final := scalar_source_board_tick
    (scalar_source_board retired sys (mem_write_bytes (sys_ram sys) pa bytes))).
  exists sys_final, retired,
    (mkHartMacroObservation HRetired
      ((fetch_txns ++ walk) ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes))).
  split; [exact Hmem|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split.
    + split.
      * eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * exact (conj Hpost_cache Hexact).
    + exact (scalar_board_machine_pmm_disabled_of_controls s paired_final Hcontrols HpmmM).
  - split.
    + split; [left; exact Hlabel|exact Hpath].
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_aligned_ram_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_aligned_ram_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_aligned_ram_store_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
