(** * Existing CLINT retirement targets exhaust the accepted native load addresses *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNativeStoreRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.

Open Scope Z_scope.

Definition scalar_clint_native_load_target (pa : paddr) (w : AccessWidth) : Prop :=
  match w with
  | W1 | W2 => False
  | W4 => exists target, pa = scalar_clint_word_address target
  | W8 => exists target, pa = scalar_board_clint_w8_load_address target
  end.

Theorem scalar_clint_native_load_target_of_decoder pa w :
  scalar_clint_window pa (width_bytes_Z w) ->
  ~ scalar_clint_native_register_rejected pa w ->
  scalar_clint_native_load_target pa w.
Proof.
  intros Hrange Haccepted.
  unfold scalar_clint_native_register_rejected in Haccepted.
  destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
    as [native |] eqn:Hdecode; [|contradiction].
  destruct (scalar_clint_native_store_route_from_register pa w native Hrange Hdecode)
    as [(-> & [Hmsip | (compare & high & Htimer)]) |
        (-> & [Hmsip | (timer & Htimer)])].
  - exists ScalarClintWordMsip0. exact Hmsip.
  - exists (ScalarClintWordTimerHalf compare high). exact Htimer.
  - exists None. exact Hmsip.
  - exists (Some timer). exact Htimer.
Qed.
