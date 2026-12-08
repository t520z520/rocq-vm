(** * Ordered source replay of translated split CLINT stores *)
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
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStoreObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedNarrowSplitStoreObserved
  ScalarAccessBoardExactPmaClintTranslatedW8SplitStoreObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedW8SplitStoreObserved
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeClassifiedObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedFirstStoreRangeClassifiedObserved
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighFaultObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstStoreHighFaultObserved
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighWordFaultObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstStoreHighWordFaultObserved
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedSecondStoreObserved.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedSplitStoreReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_split_store_replay_input i s mem : Prop :=
  scalar_exact_board_observed_clint_translated_narrow_split_store_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_narrow_split_store_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_w8_split_store_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_w8_split_store_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_first_store_range_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_first_store_range_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_accepted_first_store_high_translation_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_translation_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_accepted_first_store_high_word_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_translated_accepted_two_store_words_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_two_store_words_input
    initial_ram disk sectors i s mem.

Local Lemma replay_high_translation_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_translated_accepted_first_store_high_translation_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_translated_accepted_first_store_high_translation_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & written & code & fault & Hmem & Hnext & Hsource & Heffect & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_high_translation_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_translation_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_translation_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & written & code & fault & Hmem & Hnext & Hsource & Heffect & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_high_word_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_translated_accepted_first_store_high_word_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_translated_accepted_first_store_high_word_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & written & terminal & fault & Hmem & Hnext & Hsource & Heffect & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_high_word_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_word_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & written & terminal & fault & Hmem & Hnext & Hsource & Heffect & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_two_store_words :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_clint_translated_accepted_two_store_words_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_translated_accepted_two_store_words
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & txn_high & written & committed & Hmem & Hnext & Hsource & Hlow & Hhigh & Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_two_store_words :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_accepted_two_store_words_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_translated_accepted_two_store_words
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & txn_high & written & committed & Hmem & Hnext & Hsource & Hlow & Hhigh & Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Theorem scalar_exact_board_translated_split_store_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors scalar_exact_board_translated_split_store_replay_input.
Proof.
  unfold scalar_exact_board_translated_split_store_replay_input.
  repeat apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_clint_translated_narrow_split_store_fault_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_compressed_clint_translated_narrow_split_store_fault_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_clint_translated_w8_split_store_fault_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_compressed_clint_translated_w8_split_store_fault_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_clint_translated_first_store_range_fault_mmio_matcher.
  - apply scalar_exact_board_source_labelled_matcher_from_mmio.
    apply scalar_exact_board_observed_compressed_clint_translated_first_store_range_fault_mmio_matcher.
  - exact replay_high_translation_fault.
  - exact replay_compressed_high_translation_fault.
  - exact replay_high_word_fault.
  - exact replay_compressed_high_word_fault.
  - exact replay_two_store_words.
  - exact replay_compressed_two_store_words.
Qed.

Theorem scalar_exact_board_replay_translated_split_store_source_with_legacy_from_reset legacy
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors legacy ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (legacy i s m \/ scalar_exact_board_translated_split_store_replay_input i s m) /\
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
  - exact scalar_exact_board_translated_split_store_source_labelled_matcher.
Qed.

End TranslatedSplitStoreReplay.
