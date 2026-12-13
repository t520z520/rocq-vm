(** * Classify the first device fragment of a split CLINT doubleword *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource ScalarAccessBoardExactPmaClintW8WordPrefixRoute.

Open Scope Z_scope.

Theorem scalar_clint_w8_word_split_route pa :
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  Z.rem (bv_unsigned pa) 8 = 4 /\
  ((exists timer,
      pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
      sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4) \/
   (scalar_clint_w8_first_word_fault pa /\
    sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = None)).
Proof.
  intros Hrange Hwidth.
  assert (Hmod8 : bv_unsigned pa mod 8 <> 0).
  { intro Hmod. unfold scalar_uniform_width in Hwidth. cbn beta zeta in Hwidth.
    rewrite Hmod in Hwidth. discriminate. }
  assert (Hmod4 : bv_unsigned pa mod 4 = 0).
  { unfold scalar_uniform_width in Hwidth. cbn beta zeta in Hwidth.
    rewrite (proj2 (Z.eqb_neq _ _) Hmod8) in Hwidth.
    destruct (bv_unsigned pa mod 4 =? 0) eqn:Hfour.
    - now apply Z.eqb_eq in Hfour.
    - destruct (bv_unsigned pa mod 2 =? 0); discriminate. }
  assert (Hrem : Z.rem (bv_unsigned pa) 8 = 4).
  { rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
    pose proof (Z.mod_pos_bound (bv_unsigned pa) 8 ltac:(lia)).
    pose proof (Z.div_mod (bv_unsigned pa) 8 ltac:(lia)).
    pose proof (Z.div_mod (bv_unsigned pa) 4 ltac:(lia)).
    lia. }
  split; [exact Hrem|].
  pose proof Hrange as [Hlo Hhi].
  rewrite scalar_clint_word_window_register_width by lia.
  destruct (bool_decide (scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)))
    eqn:Hregister.
  - left.
    assert (Haccept :
        sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4)
      by (rewrite scalar_clint_word_window_register_width by lia; now rewrite Hregister).
    destruct (proj1 (scalar_clint_w8_word_prefix_classified pa Hrange Hrem) Haccept)
      as (timer & Htimer).
    exists timer. auto.
  - right. split; [|reflexivity].
    unfold scalar_clint_w8_first_word_fault.
    split; [exact Hrange|]. split.
    + unfold is_aligned. apply bool_decide_false. exact Hmod8.
    + split; [exact Hwidth|]. now apply bool_decide_eq_false in Hregister.
Qed.
