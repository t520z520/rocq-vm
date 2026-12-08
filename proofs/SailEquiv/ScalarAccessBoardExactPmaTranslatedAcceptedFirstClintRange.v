(** * A two-page access can serve only mtime's high word in its first CLINT range *)
From Stdlib Require Import List ZArith Lia Bool Arith.PeanoNat.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_clint_translated_accepted_first_range cfg cs priv access tlb va w len second
    walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  scalar_clint_window pa (Z.of_nat len) ->
  ~ scalar_clint_native_register_rejected pa (scalar_uniform_width pa len) ->
  w = W8 /\ len = 4%nat /\ snd second = 4%nat /\
  pa = scalar_clint_word_address (ScalarClintWordTimerHalf false true).
Proof.
  intros Hplan Htranslate Hwindow Haccept.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
  unfold width_bytes_Z in Hfirst.
  assert (Hbounded : 0 < Z.of_nat len < 8).
  { clear - Hfirst. destruct w; cbn [width_bytes] in Hfirst; lia. }
  set (size := Z.of_nat len) in *.
  change (~ scalar_clint_native_register_rejected pa (scalar_uniform_width pa len)) in Haccept.
  assert (Hwidth : scalar_uniform_width pa len = W4).
  { unfold scalar_uniform_width in Haccept |- *. fold size in Haccept |- *.
    destruct ((bv_unsigned pa mod 8 =? 0) && (size mod 8 =? 0))%bool eqn:Hw8.
    - exfalso. apply Bool.andb_true_iff in Hw8 as [_ Hw8]. apply Z.eqb_eq in Hw8.
      pose proof (Z.div_mod size 8 ltac:(discriminate)) as Hdiv.
      clear - Hbounded Hw8 Hdiv. lia.
    - destruct ((bv_unsigned pa mod 4 =? 0) && (size mod 4 =? 0))%bool eqn:Hw4.
      + reflexivity.
      + exfalso. apply Haccept.
        destruct ((bv_unsigned pa mod 2 =? 0) && (size mod 2 =? 0))%bool;
          unfold scalar_clint_native_register_rejected;
          apply scalar_clint_window_narrow_register_denied; [now right | now left]. }
  assert (Hwordwindow : scalar_clint_window pa (width_bytes_Z W4)).
  { pose proof (scalar_uniform_width_covers pa len) as Hcovers.
    rewrite Hwidth in Hcovers.
    change ((len / 4) * 4 = len)%nat in Hcovers.
    assert (Hfit : (4 <= len)%nat).
    { destruct (Nat.le_gt_cases 4 len) as [Hle | Hgt]; [exact Hle|].
      rewrite Nat.div_small in Hcovers by exact Hgt.
      unfold size in Hbounded. clear - Hcovers Hbounded. cbn in Hcovers. lia. }
    change (scalar_clint_window pa (Z.of_nat len)) in Hwindow.
    change (scalar_clint_window pa 4).
    unfold scalar_clint_window in *.
    assert (HfitZ : 4 <= Z.of_nat len) by exact (proj1 (Nat2Z.inj_le 4%nat len) Hfit).
    destruct Hwindow as [Hbase Hlimit]. split; [exact Hbase|].
    clear - HfitZ Hlimit. lia. }
  rewrite Hwidth in Haccept.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv access tlb va w len second
    walk pa tlb' Hplan Htranslate Hwidth Hwordwindow Haccept) as (Hw & Hfour & Hpa).
  split; [exact Hw|]. split; [exact Hfour|]. split.
  - now rewrite Hsecond, Hw, Hfour.
  - apply bv_eq. change (bv_unsigned pa = 0x0200BFFC). exact Hpa.
Qed.
