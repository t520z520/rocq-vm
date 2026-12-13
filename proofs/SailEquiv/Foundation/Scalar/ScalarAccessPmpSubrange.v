(** * PMP permission of a whole access implies permission of its subranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import PMP.

Import ListNotations.
Open Scope Z_scope.

Local Lemma pmp_no_match_subrange range addr len subaddr sublen :
  addr <= subaddr -> subaddr + sublen <= addr + len ->
  pmp_match_range range addr len = PmpNoMatch ->
  pmp_match_range range subaddr sublen = PmpNoMatch.
Proof.
  intros Hstart Hend. destruct range as [[lo hi]|]; [|auto].
  unfold pmp_match_range.
  destruct (bool_decide (addr + len <= lo \/ hi <= addr)) eqn:Hdisjoint.
  - apply bool_decide_eq_true_1 in Hdisjoint as [Hlo | Hhi].
    + rewrite bool_decide_true by (left; lia). reflexivity.
    + rewrite bool_decide_true by (right; lia). reflexivity.
  - destruct (bool_decide (lo <= addr /\ addr + len <= hi)); discriminate.
Qed.

Local Lemma pmp_full_match_subrange range addr len subaddr sublen :
  0 < sublen -> addr <= subaddr -> subaddr + sublen <= addr + len ->
  pmp_match_range range addr len = PmpFullMatch ->
  pmp_match_range range subaddr sublen = PmpFullMatch.
Proof.
  intros Hlen Hstart Hend. destruct range as [[lo hi]|]; [|discriminate].
  unfold pmp_match_range.
  destruct (bool_decide (addr + len <= lo \/ hi <= addr)); [discriminate|].
  destruct (bool_decide (lo <= addr /\ addr + len <= hi)) eqn:Hfull; [|discriminate].
  apply bool_decide_eq_true_1 in Hfull as [Hlo Hhi].
  intros _. rewrite bool_decide_false by (intros [Hbad|Hbad]; lia).
  rewrite bool_decide_true by (split; lia). reflexivity.
Qed.

Theorem pmp_check_loop_allows_subrange st priv addr len subaddr sublen acc indices :
  0 < sublen -> addr <= subaddr -> subaddr + sublen <= addr + len ->
  pmp_check_loop st priv addr len acc indices = true ->
  pmp_check_loop st priv subaddr sublen acc indices = true.
Proof.
  intros Hlen Hstart Hend. induction indices as [|i rest IH]; [exact (fun H => H)|].
  cbn [pmp_check_loop].
  destruct (pmp_match_range (pmp_entry_range st i) addr len) eqn:Hmatch.
  - rewrite (pmp_no_match_subrange _ _ _ _ _ Hstart Hend Hmatch). exact IH.
  - discriminate.
  - now rewrite (pmp_full_match_subrange _ _ _ _ _ Hlen Hstart Hend Hmatch).
Qed.

Corollary pmp_fetch_word_allows_halves st priv (pa : paddr) :
  bv_unsigned pa + 4 < bv_modulus 64 ->
  pmp_check st priv pa W4 AccFetch = true ->
  pmp_check st priv pa W2 AccFetch = true /\
  pmp_check st priv (bv_add_Z pa 2) W2 AccFetch = true.
Proof.
  intros Hbound Hallow. unfold pmp_check in *.
  cbn [width_bytes_Z width_bytes] in *.
  assert (Hpa : bv_unsigned (bv_add_Z pa 2) = bv_unsigned pa + 2).
  { rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
    pose proof (bv_unsigned_in_range 64 pa). lia. }
  split.
  - exact (pmp_check_loop_allows_subrange st priv (bv_unsigned pa) 4
      (bv_unsigned pa) 2 AccFetch all_pmp_indices ltac:(lia) ltac:(lia) ltac:(lia) Hallow).
  - rewrite Hpa.
    exact (pmp_check_loop_allows_subrange st priv (bv_unsigned pa) 4
      (bv_unsigned pa + 2) 2 AccFetch all_pmp_indices ltac:(lia) ltac:(lia) ltac:(lia) Hallow).
Qed.
