(** * Reuse observed RAM translation traps in source-labelled replay *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSourceMatcher
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaRawPagedLoadTrapOutcomeSchedule
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaRawCompressedSplitLoadLowTranslationTrapSchedule.

(** After a served translation failure no successful physical route can
    compete with the same virtual address and translation cache. *)
Lemma scalar_exact_board_failed_load_walk_has_no_served_success
    cfg cs priv tlb va base size ram fault_txns exc success_txns pa tlb' :
  translate_addr_direct cfg cs tlb priv AccLoad va fault_txns (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) fault_txns ram ram ->
  translate_addr_direct cfg cs tlb priv AccLoad va success_txns (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) success_txns ram ram ->
  False.
Proof.
  intros Hfault Hfault_bus Hsuccess Hsuccess_bus.
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb
    priv AccLoad va fault_txns (TransFault exc) success_txns (TransOk pa tlb')
    Hfault Hsuccess Hfault_bus Hsuccess_bus) as [_ Heq].
  discriminate Heq.
Qed.

Section TranslatedLoadWalkTrapSourceReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_load_walk_trap_input i s mem : Prop :=
  scalar_exact_board_observed_paged_load_trap_from_fragment_routes_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_split_load_low_translation_trap_input
    initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_load_walk_trap_source_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_load_walk_trap_input.
Proof.
  apply scalar_exact_board_source_labelled_matcher_from_ram_outcome.
  intros i sys h s waiting sf memf trace Hboundary Hpmm [Hbase|Hcompressed] Hrun.
  - exact (scalar_exact_board_ram_outcome_schedule_with_paged_load_fragment_traps_matcher
      initial_ram disk sectors i sys h s waiting sf memf trace Hboundary Hpmm (or_intror Hbase) Hrun).
  - exact (scalar_exact_board_observed_compressed_split_load_low_translation_trap_matcher
      initial_ram disk sectors i sys h s waiting sf memf trace Hboundary Hpmm Hcompressed Hrun).
Qed.
End TranslatedLoadWalkTrapSourceReplay.
