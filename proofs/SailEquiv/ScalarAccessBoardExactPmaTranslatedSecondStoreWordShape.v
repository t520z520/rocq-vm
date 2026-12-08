(** * Plan shape for a native word store in the high translated range *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
Import ListNotations.
Open Scope Z_scope.

Lemma scalar_paged_second_range_native_word_shape (va : word64) (pa : paddr) w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  scalar_uniform_width pa (snd second) = W4 ->
  w = W8 /\ len = 4%nat /\ snd second = 4%nat.
Proof.
  intros Hplan Hwidth.
  assert (Hsplit : (0 < len /\ 0 < snd second /\ len + snd second = width_bytes w)%nat).
  { clear - Hplan.
    unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    set (room := 4096 - bv_unsigned va mod 4096) in *.
    destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    assert (Hlength : Z.to_nat room = len) by congruence.
    pose proof (f_equal (fun ranges => snd (nth 1 ranges (va, 0%nat))) Hplan)
      as Hsecond.
    change ((width_bytes w - Z.to_nat room)%nat = snd second) in Hsecond.
    assert (Hz : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(reflexivity)). lia. }
    pose proof (Z2Nat.id room (Z.lt_le_incl _ _ Hz)).
    lia. }
  destruct Hsplit as (Hfirst & Hsecond & Hwhole).
  assert (Hbounded : (snd second < 8)%nat).
  { clear - Hfirst Hwhole. destruct w; cbn [width_bytes] in Hwhole; lia. }
  assert (Hfour : snd second = 4%nat).
  { unfold scalar_uniform_width in Hwidth.
    set (size := Z.of_nat (snd second)) in Hwidth.
    destruct ((bv_unsigned pa mod 8 =? 0) && (size mod 8 =? 0))%bool; [discriminate|].
    destruct ((bv_unsigned pa mod 4 =? 0) && (size mod 4 =? 0))%bool eqn:Hw4.
    - apply Bool.andb_true_iff in Hw4 as [_ Hw4]. apply Z.eqb_eq in Hw4.
      pose proof (Z.div_mod size 4 ltac:(discriminate)) as Hdiv.
      unfold size in *. clear - Hsecond Hbounded Hdiv Hw4. lia.
    - destruct ((bv_unsigned pa mod 2 =? 0) && (size mod 2 =? 0))%bool; discriminate. }
  assert (Hw : w = W8).
  { clear - Hfirst Hwhole Hfour. destruct w; cbn [width_bytes] in Hwhole; try lia; reflexivity. }
  subst w. cbn [width_bytes] in Hwhole.
  split; [reflexivity|]. split; lia.
Qed.
