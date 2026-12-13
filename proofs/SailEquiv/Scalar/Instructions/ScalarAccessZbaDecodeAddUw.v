(** * Symbolic instruction words for Zba ADD.UW *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge
  BExtEquiv_Zba ScalarAccessZbaDecode.

Open Scope Z_scope.

Theorem sail_decode_zba_adduw rs1 rs2 rd :
  Sail.ext_decode (encode_zba_register true zba_sh0 rs1 rs2 rd) =
    ST.returnM (ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, zba_sh0)).
Proof.
  scalar_zba_decode_prefix ltac:(idtac).
  scalar_zba_decode_result
    (ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, zba_sh0)) ltac:(idtac).
Qed.
