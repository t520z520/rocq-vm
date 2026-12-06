From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge ScalarAccessLrEncoding.

Open Scope Z_scope.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(** A fixed LR.D encoding useful as a concrete initialized program word:
    aq=rl=0, rs1=x10, rd=x12, rs2=x0. *)
Definition scalar_lr_d_x10_x12 : word32 := Z_to_bv 32 0x1005362F.

Lemma scalar_lr_d_x10_x12_is_encoded :
  scalar_lr_d_x10_x12 =
    scalar_lr_d_word false false (Z_to_bv 5 10) (Z_to_bv 5 12).
Proof. vm_compute. reflexivity. Qed.

Lemma scalar_lr_d_x10_x12_source_decode :
  decode32 scalar_lr_d_x10_x12 =
    Some (I_LR AW8 false false (Z_to_bv 5 12) (Z_to_bv 5 10)).
Proof.
  rewrite scalar_lr_d_x10_x12_is_encoded.
  apply scalar_lr_d_decode.
Qed.

(** This is the actual generated decoder, including its encdec arm priority
    and Ext_Zalrsc guard. Direct reduction determines whether its full prefix
    is tractable without a hand-written sequence of skipped arms. *)
Theorem scalar_lr_d_x10_x12_sail_decode :
  Sail.ext_decode scalar_lr_d_x10_x12 =
    ST.returnM (ST.LOADRES
      (false, false, ST.Regidx (Z_to_bv 5 10), 8, ST.Regidx (Z_to_bv 5 12))).
Proof. vm_compute. reflexivity. Qed.
