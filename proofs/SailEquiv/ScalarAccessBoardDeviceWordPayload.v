(** * Source and generated W4 store payloads pack the same bus value *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStore ScalarAccessStoreMacro
  ScalarAccessBoardExactPmaBareDeviceStoreWidth.

Open Scope Z_scope.

Lemma scalar_source_device_w4_store_txn_agrees (pa : paddr) (value : word64) :
  scalar_source_device_store_txn pa W4 value =
    (BusStore pa W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0)).
Proof.
  unfold scalar_source_device_store_txn.
  rewrite <- scalar_store_payload_agrees.
  unfold le_bytes_to_word64, zext64.
  change ((BusStore pa W4
    (Z_to_bv 64 (little_endian_to_bv 8
      (bv_to_little_endian 4 8 (bv_unsigned (scalar_store_payload W4 value))))),
      BusOk (Z_to_bv 64 0)) =
    (BusStore pa W4
      (bv_zero_extend 64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0))).
  rewrite little_endian_to_bv_to_little_endian by lia.
  apply f_equal with (f := fun x => (BusStore pa W4 x,
    BusOk (Z_to_bv 64 0))).
  set (data := scalar_store_payload W4 value : word32).
  change (Z_to_bv 64 (bv_unsigned data mod 2 ^ 32) = @bv_zero_extend 32 64 data).
  apply bv_eq. rewrite bv_zero_extend_unsigned by lia.
  change ((bv_unsigned data mod 2 ^ 32) mod 2 ^ 64 = bv_unsigned data).
  pose proof (bv_unsigned_in_range 32 data) as Hdata.
  change (0 <= bv_unsigned data < 2 ^ 32) in Hdata.
  rewrite (Z.mod_small _ (2 ^ 32)) by exact Hdata.
  apply Z.mod_small; lia.
Qed.
