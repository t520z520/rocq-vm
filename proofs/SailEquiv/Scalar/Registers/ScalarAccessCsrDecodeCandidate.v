(** * Selection tests at the generated CSR register and immediate alternatives *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps Bitfield CsrComposition MulEquiv_DecodeFull.

Open Scope Z_scope.

Local Lemma scalar_csr_zicsr_enabled :
  Sail.currentlyEnabled ST.Ext_Zicsr = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma scalar_csr_register_guard csr src rd imm op :
  let raw := encode_csr_raw csr src rd imm op in
  ((Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 19 15) &&
    (Sail.encdec_csrop_backwards_matches (@subrange_vec_dec 32 raw 13 12) &&
     Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 11 7))) &&
   (@eq_vec 1 (@subrange_vec_dec 32 raw 14 14) (Z_to_bv 1 0) &&
    @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) (Z_to_bv 7 0x73)))%bool = negb imm.
Proof.
  cbn zeta. rewrite (sail_low7 32), encode_csr_opcode,
    CsrComposition.sail_slice_bit14, CsrComposition.encode_csr_bit14,
    CsrComposition.sail_slice_bits13_12, CsrComposition.encode_csr_op2,
    sail_slice_rs1, encode_csr_src, sail_slice_rd, encode_csr_rd,
    !CsrComposition.reg_decoding_matches, CsrComposition.csrop_decoding_matches.
  destruct imm; reflexivity.
Qed.

Local Lemma scalar_csr_immediate_guard csr src rd imm op :
  let raw := encode_csr_raw csr src rd imm op in
  ((Sail.encdec_csrop_backwards_matches (@subrange_vec_dec 32 raw 13 12) &&
    Sail.encdec_reg_backwards_matches (@subrange_vec_dec 32 raw 11 7)) &&
   (@eq_vec 1 (@subrange_vec_dec 32 raw 14 14) (Z_to_bv 1 1) &&
    @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) (Z_to_bv 7 0x73)))%bool = imm.
Proof.
  cbn zeta. rewrite (sail_low7 32), encode_csr_opcode,
    CsrComposition.sail_slice_bit14, CsrComposition.encode_csr_bit14,
    CsrComposition.sail_slice_bits13_12, CsrComposition.encode_csr_op2,
    sail_slice_rd, encode_csr_rd,
    CsrComposition.reg_decoding_matches, CsrComposition.csrop_decoding_matches.
  destruct imm; reflexivity.
Qed.
