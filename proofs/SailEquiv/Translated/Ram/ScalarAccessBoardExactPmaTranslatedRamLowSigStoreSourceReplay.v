(** * Ordered source replay of translated stores spanning RAM and the signature device *)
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
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreObserved
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStorePmpFaultObserved
  ScalarAccessBoardExactPmaCompressedTranslatedRamLowSigHighStoreObserved
  ScalarAccessBoardExactPmaCompressedTranslatedRamLowSigHighStorePmpFaultObserved.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedRamLowSigStoreReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_ram_low_sig_store_replay_input i s mem : Prop :=
  scalar_exact_board_observed_translated_ram_low_sig_high_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_translated_ram_low_sig_high_store_pmp_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_pmp_fault_input initial_ram disk sectors i s mem.

Local Lemma replay_translated_ram_low_sig_high_store :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_ram_low_sig_high_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_translated_ram_low_sig_high_store
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & committed & ram' & Hmem & Hnext & Hsource &
        Hcommitted & Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_translated_ram_low_sig_high_store_pmp_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_ram_low_sig_high_store_pmp_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_translated_ram_low_sig_high_store_pmp_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & fault & ram' & Hmem & Hnext & Hsource &
        Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_translated_ram_low_sig_high_store :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & txn & committed & ram' & Hmem & Hnext & Hsource &
        Hcommitted & Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Local Lemma replay_compressed_translated_ram_low_sig_high_store_pmp_fault :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_pmp_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting s' mem' trace Hboundary Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_pmp_fault
    initial_ram disk sectors i sys h s waiting s' mem' trace Hboundary Hinput Hrun)
    as (sys' & h' & obs & fault & ram' & Hmem & Hnext & Hsource &
        Hsys & Hprojection & Houtcome & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  split; [exact Hsource|now rewrite Houtcome].
Qed.

Theorem scalar_exact_board_translated_ram_low_sig_store_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_ram_low_sig_store_replay_input.
Proof.
  unfold scalar_exact_board_translated_ram_low_sig_store_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact replay_translated_ram_low_sig_high_store. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact replay_translated_ram_low_sig_high_store_pmp_fault. }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact replay_compressed_translated_ram_low_sig_high_store. }
  exact replay_compressed_translated_ram_low_sig_high_store_pmp_fault.
Qed.

End TranslatedRamLowSigStoreReplay.
