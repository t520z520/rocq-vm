(** * Only a platform doubleword split can serve a first SIG word on a misaligned native load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.

Lemma scalar_sig_misaligned_native_load_first_register pa w :
  is_aligned pa w = false ->
  scalar_uniform_width pa (width_bytes w) = W4 ->
  (pa = scalar_sig_version_load_pa \/ pa = scalar_sig_platform_load_pa) ->
  w = W8 /\ pa = scalar_sig_platform_load_pa.
Proof.
  intros Hmisaligned Hwidth [-> | ->].
  - destruct w; discriminate.
  - destruct w; try discriminate. split; reflexivity.
Qed.
