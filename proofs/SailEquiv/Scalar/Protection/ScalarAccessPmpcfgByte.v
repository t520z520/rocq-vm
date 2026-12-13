(** * Exact byte legalization for the configured PMP layout *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import list decidable bitvector.definitions.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessPmpScan.

Open Scope Z_scope.

Local Lemma pmpcfg_byte_in_enumeration (v : bv 8) :
  In (bv_unsigned v) (seqZ 0 256).
Proof.
  rewrite <- list_elem_of_In, elem_of_seqZ.
  exact (bv_unsigned_in_range 8 v).
Qed.

Local Definition pmpcfg_unlocked_check n :=
  let v := Z_to_bv 8 n in
  match Sail.pmpWriteCfg (Z_to_bv 8 0) v with
  | SailRun.SI.Ret result => bool_decide (result = legalize_pmpcfg_byte (Z_to_bv 8 0) v)
  | SailRun.SI.Next _ _ => false
  end.

Local Lemma pmpcfg_unlocked_check_complete :
  forallb pmpcfg_unlocked_check (seqZ 0 256) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma sail_pmpcfg_write_unlocked_exact (v : bv 8) :
  Sail.pmpWriteCfg (Z_to_bv 8 0) v = ST.returnM (legalize_pmpcfg_byte (Z_to_bv 8 0) v).
Proof.
  pose proof (proj1 (forallb_forall _ _) pmpcfg_unlocked_check_complete
    (bv_unsigned v) (pmpcfg_byte_in_enumeration v)) as Hcheck.
  unfold pmpcfg_unlocked_check in Hcheck.
  rewrite Z_to_bv_bv_unsigned in Hcheck.
  destruct (Sail.pmpWriteCfg (Z_to_bv 8 0) v); [|discriminate].
  apply bool_decide_eq_true in Hcheck. now subst.
Qed.

Theorem sail_pmpcfg_write_byte_exact (old v : bv 8) :
  Sail.pmpWriteCfg old v = ST.returnM (legalize_pmpcfg_byte old v).
Proof.
  pose proof (sail_pmpcfg_write_unlocked_exact v) as Hwrite.
  unfold Sail.pmpWriteCfg at 1.
  rewrite ScalarAccessPmpScan.scalar_pmp_locked_eq.
  unfold legalize_pmpcfg_byte at 1.
  destruct (pmpcfg_L old); [reflexivity|].
  unfold Sail.pmpWriteCfg, legalize_pmpcfg_byte in Hwrite.
  exact Hwrite.
Qed.
