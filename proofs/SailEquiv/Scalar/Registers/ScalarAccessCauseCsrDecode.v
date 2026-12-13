(** * Generated decode for encoded CSRRW at mcause and scause *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base bitvector.definitions list.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge
  CsrComposition CsrEquiv_DecodeMscratch ScalarAccessCauseWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition cause_register_decode_check (supervisor : bool) (rd rs1 : Z) :=
  CsrEquiv_DecodeMscratch.sail_csr_decode_check (scalar_cause_addr supervisor)
    (Z_to_bv 5 rs1) (Z_to_bv 5 rd).

Local Lemma cause_csrrw_register_certificate supervisor :
  CsrEquiv_DecodeMscratch.csr_decode_table (cause_register_decode_check supervisor)
    (seqZ 0 32) (seqZ 0 32) [false] [ST.CSRRW] = true.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Local Lemma register_field_in_decode_table (r : reg_id) :
  List.In (bv_unsigned r) (seqZ 0 32).
Proof.
  rewrite <- list_elem_of_In, elem_of_seqZ.
  pose proof (bv_unsigned_in_range 5 r) as Hrange.
  change (0 <= bv_unsigned r < 32) in Hrange. lia.
Qed.

Theorem sail_decode_cause_csrrw_register supervisor rs1 rd :
  Sail.ext_decode (encode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW) =
  ST.returnM (ST.CSRReg ((scalar_cause_addr supervisor), ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)).
Proof.
  apply CsrEquiv_DecodeMscratch.sail_csr_decode_check_sound.
  assert (Himm : List.In false [false]) by (left; reflexivity).
  assert (Hop : List.In ST.CSRRW [ST.CSRRW]) by (left; reflexivity).
  pose proof (CsrEquiv_DecodeMscratch.csr_decode_table_sound (cause_register_decode_check supervisor)
    (seqZ 0 32) (seqZ 0 32) [false] [ST.CSRRW] (bv_unsigned rd) (bv_unsigned rs1)
    false ST.CSRRW (cause_csrrw_register_certificate supervisor)
    (register_field_in_decode_table rd) (register_field_in_decode_table rs1) Himm Hop) as Hcheck.
  unfold cause_register_decode_check in Hcheck.
  now rewrite !Z_to_bv_bv_unsigned in Hcheck.
Qed.

Corollary decode_cause_csrrw_register_agrees supervisor rs1 rd :
  let raw := encode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW in
  decode32 raw = Some (I_CSRReg CsrRW rd rs1 (scalar_cause_addr supervisor)) /\
  Sail.ext_decode raw =
    ST.returnM (ST.CSRReg ((scalar_cause_addr supervisor), ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)).
Proof.
  cbn zeta. split.
  - exact (vm_decode_csr_reg (scalar_cause_addr supervisor) rs1 rd ST.CSRRW).
  - exact (sail_decode_cause_csrrw_register supervisor rs1 rd).
Qed.
