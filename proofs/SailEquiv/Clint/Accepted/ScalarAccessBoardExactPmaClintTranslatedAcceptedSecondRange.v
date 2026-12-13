(** * Accepted native CLINT width in the second range of a two-page scalar access *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_clint_translated_accepted_second_range cfg cs priv access tlb va w len second
    walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat (snd second)) ->
  ~ scalar_clint_native_register_rejected pa (scalar_uniform_width pa (snd second)) ->
  w = W8 /\ len = 4%nat /\ snd second = 4%nat /\
  (pa = scalar_clint_word_address ScalarClintWordMsip0 \/
   pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false)).
Proof.
  intros Hplan Htranslate Hwindow Haccept.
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
  set (size := Z.of_nat (snd second)) in *.
  change (~ scalar_clint_native_register_rejected pa (scalar_uniform_width pa (snd second))) in Haccept.
  assert (Hwidth : scalar_uniform_width pa (snd second) = W4 /\ snd second = 4%nat).
  { unfold scalar_uniform_width in *.
    fold size in Haccept |- *.
    destruct ((bv_unsigned pa mod 8 =? 0) && (size mod 8 =? 0))%bool eqn:Hw8.
    - exfalso. apply Bool.andb_true_iff in Hw8 as [_ Hw8]. apply Z.eqb_eq in Hw8.
      pose proof (Z.div_mod size 8 ltac:(discriminate)) as Hdiv.
      unfold size in *. clear - Hsecond Hbounded Hw8 Hdiv. lia.
    - destruct ((bv_unsigned pa mod 4 =? 0) && (size mod 4 =? 0))%bool eqn:Hw4.
      + split; [reflexivity|]. apply Bool.andb_true_iff in Hw4 as [_ Hw4].
        apply Z.eqb_eq in Hw4.
        pose proof (Z.div_mod size 4 ltac:(discriminate)) as Hdiv.
        unfold size in *. clear - Hsecond Hbounded Hw4 Hdiv. lia.
      + exfalso. apply Haccept.
        destruct ((bv_unsigned pa mod 2 =? 0) && (size mod 2 =? 0))%bool;
          unfold scalar_clint_native_register_rejected;
          apply scalar_clint_window_narrow_register_denied; [now right | now left]. }
  destruct Hwidth as (Hwidth & Hfour).
  assert (Hw : w = W8).
  { clear - Hfirst Hwhole Hfour. destruct w; cbn [width_bytes] in Hwhole; try lia; reflexivity. }
  subst w. cbn [width_bytes] in Hwhole.
  assert (Hlen : len = 4%nat) by lia.
  split; [reflexivity|]. split; [exact Hlen|]. split; [exact Hfour|].
  unfold size in Hwindow. rewrite Hfour in Hwindow. rewrite Hwidth in Haccept.
  rewrite Hlen in Hplan.
  exact (scalar_clint_translated_accepted_second_word cfg cs tlb priv access
    va 4%nat second walk pa tlb' Hplan Htranslate Hwindow Haccept).
Qed.
