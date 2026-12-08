(** * Exhaustive native CLINT routes after the PMP check *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNativeStoreRoute.

Open Scope Z_scope.

Theorem scalar_clint_native_register_replay_cases pa w :
  scalar_clint_window pa (width_bytes_Z w) ->
  scalar_clint_native_register_rejected pa w \/ scalar_clint_native_store_route pa w.
Proof.
  intro Hwindow.
  unfold scalar_clint_native_register_rejected.
  destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
    as [native |] eqn:Hdecode.
  - right. eapply scalar_clint_native_store_route_from_register; eassumption.
  - now left.
Qed.

Theorem scalar_clint_native_pmp_replay_cases pmp eff pa w acc :
  scalar_clint_window pa (width_bytes_Z w) ->
  pmp_check pmp eff pa w acc = false \/
  (pmp_check pmp eff pa w acc = true /\
    (scalar_clint_native_register_rejected pa w \/ scalar_clint_native_store_route pa w)).
Proof.
  intro Hwindow.
  destruct (pmp_check pmp eff pa w acc).
  - right. split; [reflexivity|]. now apply scalar_clint_native_register_replay_cases.
  - now left.
Qed.
