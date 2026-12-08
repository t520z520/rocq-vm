(** * Ordered source replay of translated split CLINT loads *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness MacroSchedule
  BoardMmioTrace DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadAccessReplay
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighTranslationFaultObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstLoadHighTranslationFaultObserved
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadSuccessObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedSplitLoadSuccessObserved.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedSplitLoadReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Local Lemma scalar_split_load_source_round sys h s obs sys' h' s' step_no :
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' ->
  scalar_exact_board_source_labelled_round sys h obs sys' h'.
Proof.
  intros Hsource [[Hsilent _ _] _].
  split; [right; now exists sys|exact Hsilent].
Qed.

Definition scalar_exact_board_translated_split_load_replay_input i s mem : Prop :=
  scalar_exact_board_translated_split_clint_load_access_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_accepted_first_load_high_translation_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_translation_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_split_load_success_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_split_load_success_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_split_load_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors scalar_exact_board_translated_split_load_replay_input.
Proof.
  unfold scalar_exact_board_translated_split_load_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_translated_split_clint_load_access_fault_matcher.
  - intros i sys h s waiting s' mem' trace Hboundary
      [Hpage | [Hcompressed_page | [Hsuccess | Hcompressed_success]]] Hrun.
    + destruct (scalar_exact_board_observed_clint_translated_accepted_first_load_high_translation_fault
        initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hpage Hrun)
        as (sys' & h' & obs & pa & v & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
      exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
      split; [eapply scalar_split_load_source_round; eassumption|exact Hobs].
    + destruct (scalar_exact_board_observed_compressed_clint_translated_accepted_first_load_high_translation_fault
        initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hcompressed_page Hrun)
        as (sys' & h' & obs & pa & v & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
      exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
      split; [eapply scalar_split_load_source_round; eassumption|exact Hobs].
    + destruct (scalar_exact_board_observed_clint_translated_split_load_success
        initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hsuccess Hrun)
        as (sys' & h' & obs & pa_low & pa_high & vlow & vhigh & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
      exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
      split; [eapply scalar_split_load_source_round; eassumption|exact Hobs].
    + destruct (scalar_exact_board_observed_compressed_clint_translated_split_load_success
        initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hcompressed_success Hrun)
        as (sys' & h' & obs & pa_low & pa_high & vlow & vhigh & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
      exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
      split; [eapply scalar_split_load_source_round; eassumption|exact Hobs].
Qed.

Theorem scalar_exact_board_replay_translated_split_load_source_with_legacy_from_reset legacy
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors legacy ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (legacy i s m \/ scalar_exact_board_translated_split_load_replay_input i s m) /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hlegacy Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_source_labelled_matcher_union.
  - exact (scalar_exact_board_source_labelled_matcher_from_mmio
      initial_ram disk sectors legacy Hlegacy).
  - exact scalar_exact_board_translated_split_load_source_labelled_matcher.
Qed.

End TranslatedSplitLoadReplay.
