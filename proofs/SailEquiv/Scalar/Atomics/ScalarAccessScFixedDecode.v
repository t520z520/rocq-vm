(** * A concrete SC.D register encoding checked by both decoders *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition scalar_sc_d_x10_x11_x12 : word32 := Z_to_bv 32 0x18b5362f.

Lemma scalar_sc_d_x10_x11_x12_low_two :
  bv_extract 0 2 scalar_sc_d_x10_x11_x12 = Z_to_bv 2 3.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Theorem scalar_sc_d_x10_x11_x12_source_decode :
  decode32 scalar_sc_d_x10_x11_x12 =
    Some (I_SC AW8 false false (Z_to_bv 5 12) (Z_to_bv 5 10) (Z_to_bv 5 11)).
Proof. vm_compute. f_equal. f_equal; apply bv_eq; reflexivity. Qed.

Theorem scalar_sc_d_x10_x11_x12_sail_decode :
  Sail.ext_decode scalar_sc_d_x10_x11_x12 =
    ST.returnM (ST.STORECON (false, false, ST.Regidx (Z_to_bv 5 11),
      ST.Regidx (Z_to_bv 5 10), 8, ST.Regidx (Z_to_bv 5 12))).
Proof. vm_compute. reflexivity. Qed.
