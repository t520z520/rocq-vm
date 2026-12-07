(** * Generated decode for encoded CSRRWI at mcause and scause *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base bitvector.definitions list.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition CsrEquiv_DecodeMscratch
  ScalarAccessCauseWrite ScalarAccessCauseCsrDecode.

Import ListNotations.
Open Scope Z_scope.

Local Lemma cause_csrrwi_certificate supervisor :
  CsrEquiv_DecodeMscratch.csr_decode_table
    (ScalarAccessCauseCsrDecode.cause_register_decode_check supervisor)
    (seqZ 0 32) (seqZ 0 32) [true] [ST.CSRRW] = true.
Proof. destruct supervisor; vm_compute; reflexivity. Qed.

Theorem sail_decode_cause_csrrwi supervisor uimm rd :
  Sail.ext_decode (encode_csr_imm (scalar_cause_addr supervisor) uimm rd ST.CSRRW) =
  ST.returnM (ST.CSRImm (scalar_cause_addr supervisor, uimm, ST.Regidx rd, ST.CSRRW)).
Proof.
  apply CsrEquiv_DecodeMscratch.sail_csr_decode_check_sound.
  assert (Himm : List.In true [true]) by (left; reflexivity).
  assert (Hop : List.In ST.CSRRW [ST.CSRRW]) by (left; reflexivity).
  pose proof (CsrEquiv_DecodeMscratch.csr_decode_table_sound
    (ScalarAccessCauseCsrDecode.cause_register_decode_check supervisor)
    (seqZ 0 32) (seqZ 0 32) [true] [ST.CSRRW] (bv_unsigned rd) (bv_unsigned uimm)
    true ST.CSRRW (cause_csrrwi_certificate supervisor)
    (ScalarAccessCauseCsrDecode.register_field_in_decode_table rd)
    (ScalarAccessCauseCsrDecode.register_field_in_decode_table uimm) Himm Hop) as Hcheck.
  unfold ScalarAccessCauseCsrDecode.cause_register_decode_check in Hcheck.
  now rewrite !Z_to_bv_bv_unsigned in Hcheck.
Qed.

Corollary decode_cause_csrrwi_agrees supervisor uimm rd :
  let raw := encode_csr_imm (scalar_cause_addr supervisor) uimm rd ST.CSRRW in
  decode32 raw = Some (I_CSRImm CsrRW rd uimm (scalar_cause_addr supervisor)) /\
  Sail.ext_decode raw =
    ST.returnM (ST.CSRImm (scalar_cause_addr supervisor, uimm, ST.Regidx rd, ST.CSRRW)).
Proof.
  cbn zeta. split.
  - exact (vm_decode_csr_imm (scalar_cause_addr supervisor) uimm rd ST.CSRRW).
  - exact (sail_decode_cause_csrrwi supervisor uimm rd).
Qed.
