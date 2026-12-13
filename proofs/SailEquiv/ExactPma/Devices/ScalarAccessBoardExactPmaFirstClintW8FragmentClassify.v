(** * Classify a short CLINT fragment in an RVC W8 split store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart CSR PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessSourceGeometry.

Open Scope Z_scope.

Lemma scalar_first_false_or_all_true (n : nat) (f : nat -> bool) :
  (exists i, (i < n)%nat /\ f i = false /\ (forall j, (j < i)%nat -> f j = true)) \/
  (forall i, (i < n)%nat -> f i = true).
Proof.
  induction n as [|n IH] in f |- *.
  - right. intros i Hi. lia.
  - destruct (f 0%nat) eqn:Hzero.
    + destruct (IH (fun i => f (S i))) as [[i [Hi [Hfalse Hbefore]]] | Hall].
      * left. exists (S i). split; [lia|]. split; [exact Hfalse|].
        intros j Hj. destruct j as [|j]; [exact Hzero|]. apply Hbefore. lia.
      * right. intros [|i] Hi; [exact Hzero|]. apply Hall. lia.
    + left. exists 0%nat. split; [lia|]. split; [exact Hzero|]. intros j Hj. lia.
Qed.

Definition scalar_first_clint_w8_fragment_accepted
    (cs : CsrState) (eff : PrivilegeMode) (pa : paddr) (len : nat) : Prop :=
  len = 4%nat /\ scalar_uniform_width pa len = W4 /\
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
  ~ scalar_clint_native_register_rejected pa W4.

Definition scalar_first_clint_w8_fragment_rejected
    (cs : CsrState) (eff : PrivilegeMode) (pa : paddr) (len : nat) : Prop :=
  scalar_aligned_odd_range pa len = true \/
  (scalar_aligned_odd_range pa len = false /\
   exists denied : option nat,
     match denied with
     | Some i => (i < len / width_bytes (scalar_uniform_width pa len))%nat /\
         (forall j, (j < i)%nat ->
           pmp_check (csr_pmp cs) eff
             (bv_add_Z pa (Z.of_nat j * width_bytes_Z (scalar_uniform_width pa len)))
             (scalar_uniform_width pa len) AccStore = true) /\
         pmp_check (csr_pmp cs) eff
           (bv_add_Z pa (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa len)))
           (scalar_uniform_width pa len) AccStore = false
     | None => (width_bytes (scalar_uniform_width pa len) <= len)%nat /\
         scalar_clint_native_register_rejected pa (scalar_uniform_width pa len) /\
         forall i, (i < len / width_bytes (scalar_uniform_width pa len))%nat ->
           pmp_check (csr_pmp cs) eff
             (bv_add_Z pa (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa len)))
             (scalar_uniform_width pa len) AccStore = true
     end).

Theorem scalar_exact_board_first_clint_w8_fragment_classify
    cs eff pa len :
  (0 < len < 8)%nat ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_first_clint_w8_fragment_accepted cs eff pa len \/
  scalar_first_clint_w8_fragment_rejected cs eff pa len.
Proof.
  intros Hlen Hwindow.
  unfold scalar_first_clint_w8_fragment_accepted, scalar_first_clint_w8_fragment_rejected.
  pose proof (scalar_uniform_width_covers pa len) as Hcovers.
  change ((len / width_bytes (scalar_uniform_width pa len)) *
      width_bytes (scalar_uniform_width pa len) = len)%nat in Hcovers.
  assert (Hfits : (width_bytes (scalar_uniform_width pa len) <= len)%nat).
  { destruct (Nat.le_gt_cases (width_bytes (scalar_uniform_width pa len)) len)
      as [Hle | Hgt]; [exact Hle|].
    rewrite Nat.div_small in Hcovers by exact Hgt. lia. }
  destruct (scalar_uniform_width pa len) eqn:Hchunk.
  -
    cbn [width_bytes] in Hfits.
    destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
    + right. left. reflexivity.
    + right. right. split; [reflexivity|].
      assert (Hwindow1 : scalar_clint_window pa 1).
      { unfold scalar_clint_window in *. lia. }
      pose proof (scalar_clint_window_native_register_rejection pa W1 Hwindow1) as Hnative.
      assert (Hreject : scalar_clint_native_register_rejected pa W1)
        by (apply (proj2 Hnative); exact I).
      destruct (scalar_first_false_or_all_true (len / width_bytes W1)
        (fun i => pmp_check (csr_pmp cs) eff
          (bv_add_Z pa (Z.of_nat i * width_bytes_Z W1)) W1 AccStore))
        as [[i [Hi [Hfalse Hbefore]]] | Hall].
      * exists (Some i). simpl. split; [exact Hi|]. split; [exact Hbefore|exact Hfalse].
      * exists None. simpl. split; [cbn [width_bytes]; lia|]. split; [exact Hreject|exact Hall].
  -
    cbn [width_bytes] in Hfits.
    destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
    + right. left. reflexivity.
    + right. right. split; [reflexivity|].
      assert (Hwindow2 : scalar_clint_window pa 2).
      { unfold scalar_clint_window in *. lia. }
      pose proof (scalar_clint_window_native_register_rejection pa W2 Hwindow2) as Hnative.
      assert (Hreject : scalar_clint_native_register_rejected pa W2)
        by (apply (proj2 Hnative); exact I).
      destruct (scalar_first_false_or_all_true (len / width_bytes W2)
        (fun i => pmp_check (csr_pmp cs) eff
          (bv_add_Z pa (Z.of_nat i * width_bytes_Z W2)) W2 AccStore))
        as [[i [Hi [Hfalse Hbefore]]] | Hall].
      * exists (Some i). simpl. split; [exact Hi|]. split; [exact Hbefore|exact Hfalse].
      * exists None. simpl. split; [cbn [width_bytes]; lia|]. split; [exact Hreject|exact Hall].
  - cbn [width_bytes] in Hfits, Hcovers.
    assert (Hlen4 : len = 4%nat).
    { cbn [width_bytes] in Hfits, Hcovers.
      destruct len as [|[|[|[|[|[|[|[|n]]]]]]]]; simpl in *; try lia; reflexivity. }
    subst len.
    destruct (scalar_aligned_odd_range pa 4%nat) eqn:Hodd.
    + right. left. reflexivity.
    + destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hpmp.
      * assert (Hnative_dec : Decision (scalar_clint_native_register_rejected pa W4))
          by (unfold scalar_clint_native_register_rejected; apply _).
        destruct Hnative_dec as [Hnative | Hnotnative].
        -- right. right. split; [reflexivity|]. exists None. simpl.
           split; [reflexivity|]. split; [exact Hnative|].
           intros i Hi. assert (i = 0%nat) by (cbn [width_bytes] in Hi; lia).
           subst i. rewrite bv_add_Z_0. exact Hpmp.
        -- left. repeat split; assumption.
      * right. right. split; [reflexivity|]. exists (Some 0%nat). simpl.
        split; [cbn [width_bytes]; lia|]. split.
        -- intros j Hj. lia.
        -- rewrite bv_add_Z_0. exact Hpmp.
  - cbn [width_bytes] in Hfits. lia.
Qed.
