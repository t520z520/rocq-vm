(** * Source-labelled replay for translated CLINT then SIG stores *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighSigObserved
  ScalarAccessBoardExactPmaCompressedClintTranslatedAcceptedFirstStoreHighSigObserved.

Section TranslatedHighSigStoreReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_translated_high_sig_store_replay_input i s mem : Prop :=
  scalar_exact_board_observed_clint_translated_accepted_first_store_high_sig_input
    initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_sig_input
    initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_high_sig_store_source_labelled_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_high_sig_store_replay_input.
Proof.
  unfold scalar_exact_board_translated_high_sig_store_replay_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - intros i sys h s waiting final mem trace Hboundary Hinput Hrun.
    destruct (scalar_exact_board_observed_clint_translated_accepted_first_store_high_sig
      initial_ram disk sectors i sys h s waiting final mem trace Hboundary Hinput Hrun)
      as (sys' & h' & observation & txn & txn_high & written & committed &
          Hmemory & Hnext & Hsource & Htimer & Hcommit & Hsys & Hmmio & Houtcome & Hobs & Hclock).
    exists sys', h', observation.
    split; [exact Hmemory|]. split; [exact Hnext|].
    split; [exact Hsource|now rewrite Houtcome].
  - intros i sys h s waiting final mem trace Hboundary Hinput Hrun.
    destruct (scalar_exact_board_observed_compressed_clint_translated_accepted_first_store_high_sig
      initial_ram disk sectors i sys h s waiting final mem trace Hboundary Hinput Hrun)
      as (sys' & h' & observation & txn & txn_high & written & committed &
          Hmemory & Hnext & Hsource & Htimer & Hcommit & Hsys & Hmmio & Houtcome & Hobs & Hclock).
    exists sys', h', observation.
    split; [exact Hmemory|]. split; [exact Hnext|].
    split; [exact Hsource|now rewrite Houtcome].
Qed.

End TranslatedHighSigStoreReplay.
