(** * Access-width classification for the CLINT aperture *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Open Scope Z_scope.

Theorem scalar_clint_window_misaligned_split_cases pa w :
  scalar_clint_window pa (width_bytes_Z w) ->
  is_aligned pa w = false ->
  (exists chunk, scalar_clint_window_narrow_split pa w chunk) \/
  (w = W8 /\ scalar_clint_window pa 8 /\ scalar_uniform_width pa 8%nat = W4).
Proof.
  intros Hrange Halign.
  assert (Hmod : (bv_unsigned pa mod width_bytes_Z w =? 0) = false).
  { apply Z.eqb_neq. unfold is_aligned in Halign. now apply bool_decide_eq_false_1 in Halign. }
  destruct w.
  - change ((bv_unsigned pa mod 1 =? 0) = false) in Hmod.
    rewrite Z.mod_1_r in Hmod. discriminate.
  - left. exists W1.
    assert (Hwidth : scalar_uniform_width pa 2%nat = W1).
    { change ((if (bv_unsigned pa mod 8 =? 0) && false then W8 else
        if (bv_unsigned pa mod 4 =? 0) && false then W4 else
        if (bv_unsigned pa mod 2 =? 0) && true then W2 else W1) = W1).
      change ((bv_unsigned pa mod 2 =? 0) = false) in Hmod.
      now rewrite !Bool.andb_false_r, Bool.andb_true_r, Hmod. }
    exact (conj (or_introl eq_refl) (conj (or_introl eq_refl) (conj Hrange (conj Halign Hwidth)))).
  - assert (Hwidth : scalar_uniform_width pa 4%nat =
        if (bv_unsigned pa mod 2 =? 0) then W2 else W1).
    { change ((if (bv_unsigned pa mod 8 =? 0) && false then W8 else
        if (bv_unsigned pa mod 4 =? 0) && true then W4 else
        if (bv_unsigned pa mod 2 =? 0) && true then W2 else W1) =
        if (bv_unsigned pa mod 2 =? 0) then W2 else W1).
      change ((bv_unsigned pa mod 4 =? 0) = false) in Hmod.
      now rewrite Bool.andb_false_r, !Bool.andb_true_r, Hmod. }
    left. destruct (bv_unsigned pa mod 2 =? 0).
    + exists W2.
      exact (conj (or_intror (or_introl eq_refl))
        (conj (or_intror eq_refl) (conj Hrange (conj Halign Hwidth)))).
    + exists W1.
      exact (conj (or_intror (or_introl eq_refl))
        (conj (or_introl eq_refl) (conj Hrange (conj Halign Hwidth)))).
  - assert (Hwidth : scalar_uniform_width pa 8%nat =
        if (bv_unsigned pa mod 4 =? 0) then W4 else
        if (bv_unsigned pa mod 2 =? 0) then W2 else W1).
    { change ((if (bv_unsigned pa mod 8 =? 0) && true then W8 else
        if (bv_unsigned pa mod 4 =? 0) && true then W4 else
        if (bv_unsigned pa mod 2 =? 0) && true then W2 else W1) =
        if (bv_unsigned pa mod 4 =? 0) then W4 else
        if (bv_unsigned pa mod 2 =? 0) then W2 else W1).
      change ((bv_unsigned pa mod 8 =? 0) = false) in Hmod.
      now rewrite !Bool.andb_true_r, Hmod. }
    destruct (bv_unsigned pa mod 4 =? 0).
    + right. exact (conj eq_refl (conj Hrange Hwidth)).
    + left. destruct (bv_unsigned pa mod 2 =? 0).
      * exists W2.
        exact (conj (or_intror (or_intror eq_refl))
          (conj (or_intror eq_refl) (conj Hrange (conj Halign Hwidth)))).
      * exists W1.
        exact (conj (or_intror (or_intror eq_refl))
          (conj (or_introl eq_refl) (conj Hrange (conj Halign Hwidth)))).
Qed.
