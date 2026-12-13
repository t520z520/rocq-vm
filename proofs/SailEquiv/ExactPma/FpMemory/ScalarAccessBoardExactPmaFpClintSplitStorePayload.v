(** * Payload bridge for a compressed FP split store routed through CLINT and RAM *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast FloatOps Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpStoreExecution ScalarAccessStoreMacro
  ScalarAccessExecuteStore ScalarAccessVirtualWrite SailBridge HartStateEquiv FloatEquiv_Freg.

Open Scope Z_scope.

Lemma scalar_exact_board_fp64_store_payload_agrees (value : word64) :
  scalar_sail_fp_store_data Fp64 value = scalar_store_payload W8 value.
Proof. reflexivity. Qed.

Lemma scalar_exact_board_fp64_store_payload_hart_agrees `{FloatOps}
    h body (src : freg_id) :
  R_hart h body ->
  scalar_sail_fp_store_data Fp64 (sail_fread body src) =
    scalar_store_payload W8 (read_freg h src).
Proof.
  intro Hhart.
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (read_freg h src = sail_fread2 body src) in Hfreg.
  change (scalar_sail_fp_store_data Fp64 (sail_fread2 body src) =
    scalar_store_payload W8 (read_freg h src)).
  rewrite <- Hfreg.
  apply scalar_exact_board_fp64_store_payload_agrees.
Qed.

Lemma scalar_exact_board_fp64_clint_low_piece_agrees (value : word64) :
  scalar_virtual_store_piece 8 (scalar_sail_fp_store_data Fp64 value) 0 4 =
  scalar_virtual_store_piece 8 (scalar_store_payload W8 value) 0 4.
Proof. rewrite scalar_exact_board_fp64_store_payload_agrees. reflexivity. Qed.

Lemma scalar_exact_board_fp64_clint_low_piece_hart_agrees `{FloatOps}
    h body (src : freg_id) :
  R_hart h body ->
  scalar_virtual_store_piece 8 (scalar_sail_fp_store_data Fp64 (sail_fread body src)) 0 4 =
  scalar_virtual_store_piece 8 (scalar_store_payload W8 (read_freg h src)) 0 4.
Proof.
  intro Hhart. rewrite (scalar_exact_board_fp64_store_payload_hart_agrees h body src Hhart).
  reflexivity.
Qed.
