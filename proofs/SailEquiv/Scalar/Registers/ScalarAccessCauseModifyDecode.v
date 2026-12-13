(** * Generated decoder certificate for set and clear of mcause and scause *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base bitvector.definitions list.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition CsrEquiv_DecodeMscratch
  ScalarAccessCauseWrite ScalarAccessCauseCsrDecode.

Import ListNotations.
Open Scope Z_scope.

Local Lemma cause_modify_certificate supervisor :
  CsrEquiv_DecodeMscratch.csr_decode_table
    (ScalarAccessCauseCsrDecode.cause_register_decode_check supervisor)
    [0; 1] (seqZ 1 31) [false; true] [ST.CSRRS; ST.CSRRC] = true.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Theorem sail_decode_cause_modify supervisor operand rd immediate clear :
  let addr := scalar_cause_addr supervisor in
  let op := if clear : bool then ST.CSRRC else ST.CSRRS in
  (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) ->
  bv_unsigned operand <> 0 ->
  Sail.ext_decode (encode_csr_raw addr operand rd immediate op) =
  ST.returnM (CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op).
Proof.
  intros addr op Hrd Hnonzero. apply CsrEquiv_DecodeMscratch.sail_csr_decode_check_sound.
  assert (Hoperand : In (bv_unsigned operand) (seqZ 1 31)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    pose proof (bv_unsigned_in_range 5 operand) as Hrange.
    change (0 <= bv_unsigned operand < 32) in Hrange. lia. }
  assert (Hrdz : In (bv_unsigned rd) [0; 1]).
  { destruct Hrd as [-> | ->]; cbn; auto. }
  assert (Himm : In immediate [false; true]) by (destruct immediate; simpl; auto).
  assert (Hop : In op [ST.CSRRS; ST.CSRRC]) by (unfold op; destruct clear; simpl; auto).
  pose proof (CsrEquiv_DecodeMscratch.csr_decode_table_sound
    (ScalarAccessCauseCsrDecode.cause_register_decode_check supervisor)
    [0; 1] (seqZ 1 31) [false; true] [ST.CSRRS; ST.CSRRC]
    (bv_unsigned rd) (bv_unsigned operand) immediate op
    (cause_modify_certificate supervisor) Hrdz Hoperand Himm Hop) as Hcheck.
  unfold ScalarAccessCauseCsrDecode.cause_register_decode_check in Hcheck.
  now rewrite !Z_to_bv_bv_unsigned in Hcheck.
Qed.
