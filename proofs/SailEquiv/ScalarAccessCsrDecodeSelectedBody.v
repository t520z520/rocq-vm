(** * Reconstruction of the selected generated CSR decoder alternatives *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps CsrComposition.

Open Scope Z_scope.

Definition scalar_generated_csr_register_candidate (raw : word32) : ST.M (option ST.instruction) :=
  ST.Defs.bind (Sail.encdec_reg_backwards (@subrange_vec_dec 32 raw 19 15)) (fun src =>
  ST.Defs.bind (Sail.encdec_csrop_backwards (@subrange_vec_dec 32 raw 13 12)) (fun op =>
  ST.Defs.bind (Sail.encdec_reg_backwards (@subrange_vec_dec 32 raw 11 7)) (fun rd =>
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Zicsr) (fun enabled =>
    ST.returnM (if enabled then Some (ST.CSRReg (@subrange_vec_dec 32 raw 31 20, src, rd, op))
      else None))))).

Definition scalar_generated_csr_immediate_candidate (raw : word32) : ST.M (option ST.instruction) :=
  ST.Defs.bind (Sail.encdec_csrop_backwards (@subrange_vec_dec 32 raw 13 12)) (fun op =>
  ST.Defs.bind (Sail.encdec_reg_backwards (@subrange_vec_dec 32 raw 11 7)) (fun rd =>
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Zicsr) (fun enabled =>
    ST.returnM (if enabled then Some (ST.CSRImm (@subrange_vec_dec 32 raw 31 20,
      @subrange_vec_dec 32 raw 19 15, rd, op)) else None)))).

Local Lemma scalar_csr_zicsr_is_enabled :
  Sail.currentlyEnabled ST.Ext_Zicsr = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Theorem scalar_generated_csr_register_candidate_correct csr src rd imm op :
  scalar_generated_csr_register_candidate (encode_csr_raw csr src rd imm op) =
  ST.returnM (Some (ST.CSRReg (csr, ST.Regidx src, ST.Regidx rd, op))).
Proof.
  unfold scalar_generated_csr_register_candidate.
  rewrite CsrComposition.sail_slice_bits31_20, encode_csr_csr,
    CsrComposition.sail_slice_bits13_12, CsrComposition.encode_csr_op2,
    sail_slice_rs1, encode_csr_src, sail_slice_rd, encode_csr_rd,
    !CsrComposition.reg_decoding_id, CsrComposition.csrop_decoding_id, scalar_csr_zicsr_is_enabled.
  reflexivity.
Qed.

Theorem scalar_generated_csr_immediate_candidate_correct csr src rd imm op :
  scalar_generated_csr_immediate_candidate (encode_csr_raw csr src rd imm op) =
  ST.returnM (Some (ST.CSRImm (csr, src, ST.Regidx rd, op))).
Proof.
  unfold scalar_generated_csr_immediate_candidate.
  rewrite CsrComposition.sail_slice_bits31_20, encode_csr_csr,
    CsrComposition.sail_slice_bits13_12, CsrComposition.encode_csr_op2,
    sail_slice_rs1, encode_csr_src, sail_slice_rd, encode_csr_rd,
    CsrComposition.reg_decoding_id, CsrComposition.csrop_decoding_id, scalar_csr_zicsr_is_enabled.
  reflexivity.
Qed.
