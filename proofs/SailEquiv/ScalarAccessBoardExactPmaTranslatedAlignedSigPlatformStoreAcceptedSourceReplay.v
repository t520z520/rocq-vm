(** * Ordered source replay of translated aligned SIG platform writes *)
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
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedObserved
  ScalarAccessBoardExactPmaCompressedTranslatedAlignedSigPlatformStoreAcceptedObserved.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedAlignedSigPlatformStoreReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_aligned_sig_platform_store_accepted_replay_input i s mem : Prop :=
  scalar_exact_board_observed_translated_aligned_sig_platform_store_accepted_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_translated_aligned_sig_platform_store_accepted_input initial_ram disk sectors i s mem.

Local Lemma replay_translated_aligned_sig_platform_store_accepted :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_aligned_sig_platform_store_accepted_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_translated_aligned_sig_platform_store_accepted
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & Hmem & Hnext & Hsource &
        Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_translated_aligned_sig_platform_store_accepted :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_translated_aligned_sig_platform_store_accepted_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_translated_aligned_sig_platform_store_accepted
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & Hmem & Hnext & Hsource &
        Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Theorem scalar_exact_board_translated_aligned_sig_platform_store_accepted_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_aligned_sig_platform_store_accepted_replay_input.
Proof.
  unfold scalar_exact_board_translated_aligned_sig_platform_store_accepted_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - exact replay_translated_aligned_sig_platform_store_accepted.
  - exact replay_compressed_translated_aligned_sig_platform_store_accepted.
Qed.

End TranslatedAlignedSigPlatformStoreReplay.
