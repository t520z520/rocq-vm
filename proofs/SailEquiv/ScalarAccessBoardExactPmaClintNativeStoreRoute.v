(** * Select the existing successful replay route from a native CLINT decoder hit *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVMProofs.SailEquiv Require Import ClintEquiv_TimerW4Store
  ScalarAccessBoardMsipRoute ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardClintDoublewordWindowRoute ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Open Scope Z_scope.

Definition scalar_clint_native_store_route (pa : paddr) (w : AccessWidth) : Prop :=
  (w = W4 /\
    (pa = scalar_board_msip0_write_pa \/
      exists compare high, pa = sail_clint_timer_word_store_pa compare high)) \/
  (w = W8 /\
    (pa = scalar_board_msip0_write_pa \/
      exists timer, pa = scalar_board_clint_timer_address timer)).

Theorem scalar_clint_native_store_route_from_register pa w native :
  scalar_clint_window pa (width_bytes_Z w) ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  scalar_clint_native_store_route pa w.
Proof.
  intros Hrange Hdecode.
  assert (Haddr : forall z, 0 <= z < 2 ^ 64 ->
    bv_unsigned pa - 0x02000000 = z - 0x02000000 -> pa = Z_to_bv 64 z).
  { intros z Hz Hoff. apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap_small by exact Hz. lia. }
  destruct w.
  - rewrite scalar_clint_window_narrow_register_denied in Hdecode by now left. discriminate.
  - rewrite scalar_clint_window_narrow_register_denied in Hdecode by now right. discriminate.
  - change (scalar_clint_window pa 4) in Hrange.
    unfold scalar_clint_window in Hrange.
    rewrite scalar_clint_word_window_register_width in Hdecode by lia.
    destruct (bool_decide (scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000))) eqn:Hreg;
      [|discriminate].
    apply bool_decide_eq_true in Hreg.
    left. split; [reflexivity|].
    unfold scalar_clint_word_register_offset in Hreg.
    destruct Hreg as [Hmsip | [Hcmp | [Hcmph | [Htime | Htimeh]]]].
    + left. unfold scalar_board_msip0_write_pa. apply Haddr; lia.
    + right. exists true, false. cbn [sail_clint_timer_word_store_pa]. apply Haddr; lia.
    + right. exists true, true. cbn [sail_clint_timer_word_store_pa]. apply Haddr; lia.
    + right. exists false, false. cbn [sail_clint_timer_word_store_pa]. apply Haddr; lia.
    + right. exists false, true. cbn [sail_clint_timer_word_store_pa]. apply Haddr; lia.
  - change (scalar_clint_window pa 8) in Hrange.
    unfold scalar_clint_window in Hrange.
    rewrite scalar_clint_doubleword_window_register_width in Hdecode by lia.
    destruct (bool_decide (scalar_clint_doubleword_register_offset (bv_unsigned pa - 0x02000000))) eqn:Hreg;
      [|discriminate].
    apply bool_decide_eq_true in Hreg.
    right. split; [reflexivity|].
    unfold scalar_clint_doubleword_register_offset in Hreg.
    destruct Hreg as [Hmsip | [Hcmp | Htime]].
    + left. unfold scalar_board_msip0_write_pa. apply Haddr; lia.
    + right. exists ScalarClintMtimecmp0. change (pa = Z_to_bv 64 0x02004000). apply Haddr; lia.
    + right. exists ScalarClintMtime. change (pa = Z_to_bv 64 0x0200BFF8). apply Haddr; lia.
Qed.
