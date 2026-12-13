(** * Relate the generated load writeback to the source FP register update *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  FloatEquiv_Freg FloatEquiv_Dirty ScalarAccessFpMoveState ScalarAccessFpSignState.

Open Scope Z_scope.

Theorem scalar_fp_load32_writeback_agrees h s rd bytes :
  R_hart h s ->
  R_hart
    (write_freg h rd (box_f32 (bv_extract 0 32 (le_bytes_to_word64 bytes))))
    (fp_dirty_fd (fp_write_freg s rd
      (@Sail.nan_box 32 64 (bv_extract 0 32 (le_bytes_to_word64 bytes))))).
Proof.
  intro Hrelated.
  exact (scalar_fp_write_freg_hart_agrees h s rd _ Hrelated).
Qed.

Theorem scalar_fp_load64_writeback_agrees h s rd bytes :
  R_hart h s ->
  R_hart (write_freg h rd (le_bytes_to_word64 bytes))
    (fp_dirty_fd (fp_write_freg s rd (@Sail.nan_box 64 64 (le_bytes_to_word64 bytes)))).
Proof.
  intro Hrelated. rewrite ScalarAccessFpMoveState.scalar_sail_nan_box64.
  exact (scalar_fp_write_freg_hart_agrees h s rd _ Hrelated).
Qed.
