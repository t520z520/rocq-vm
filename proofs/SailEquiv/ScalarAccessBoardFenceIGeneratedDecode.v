(** * Symbolic agreement for every FENCE.I field combination *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailWordOps
  MulEquiv_DecodeFull ScalarAccessCsrDecodeRawPrefix
  ScalarAccessBoardFenceIGeneratedPrefix ScalarAccessBoardFenceIGeneratedPrefix352
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIEncoding.

Open Scope Z_scope.

Local Ltac scalar_fencei_skip_svinval_guard raw opcode funct :=
  lazymatch goal with
  | |- ST.Defs.bind
      (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval) (ST.returnM ?test))
      ?branch = _ =>
      refine (eq_trans
        (ScalarAccessBoardFenceIGeneratedPrefix.scalar_fencei_skip_svinval test branch
          ltac:(scalar_fencei_reject_guard raw opcode funct)) _);
      cbn beta iota zeta
  end.

Theorem scalar_fencei_generated_decode_raw raw :
  scalar_fencei_decode_fields raw ->
  Sail.ext_decode raw = ST.returnM (scalar_fencei_fields_instruction
    (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw)).
Proof.
  intro fields.
  scalar_csr_decoder_resume scalar_fencei_decoder_prefix_352 raw fields.
  destruct fields as [opcode funct].
  assert (Hopcode_match : @eq_vec 7 (@subrange_vec_dec 32 raw 6 0) ('b"0001111") = true).
  { apply eq_vec_true_iff. rewrite (sail_low7 32).
    change (bv_extract 0 7 raw = Z_to_bv 7 0xf). exact opcode. }
  assert (Hfunct_match : @eq_vec 3 (@subrange_vec_dec 32 raw 14 12) ('b"001") = true).
  { apply eq_vec_true_iff. rewrite sail_slice_funct3.
    change (bv_extract 12 3 raw = Z_to_bv 3 1). exact funct. }
  repeat first [scalar_fencei_skip_svinval_guard raw opcode funct
               |scalar_fencei_decoder_peel raw opcode funct].
  lazymatch goal with
  | |- ST.Defs.bind (if ?guard then ?candidate else ST.returnM None) ?k = _ =>
      let Hguard := fresh "Hfence" in
      assert (Hguard : guard = true) by
        (repeat first [
          solve [apply MulEquiv_DecodeFull.reg_decoding_matches
                | exact Hfunct_match | exact Hopcode_match | reflexivity]
          | apply andb_true_iff; split]);
      rewrite Hguard at 1; cbn beta iota zeta;
      let Hcandidate := fresh "Hcandidate" in
      assert (Hcandidate : candidate = ST.returnM (Some (scalar_fencei_fields_instruction
        (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw)))) by
        (rewrite sail_slice_imm12, sail_slice_rs1, sail_slice_rd,
          !MulEquiv_DecodeFull.reg_decoding_id; reflexivity);
      rewrite Hcandidate at 1; reflexivity
  | |- ST.Defs.bind ?computation _ = _ => idtac "unmatched FENCE.I computation" computation; fail
  end.
Qed.

Theorem scalar_fencei_generated_fields_decode imm rs rd :
  Sail.ext_decode (scalar_fencei_fields_word imm rs rd) =
    ST.returnM (scalar_fencei_fields_instruction imm rs rd).
Proof.
  destruct (scalar_fencei_fields_projections imm rs rd) as
    (opcode & Hrd & funct & Hrs & Himm).
  now rewrite (scalar_fencei_generated_decode_raw _ (conj opcode funct)), Himm, Hrs, Hrd.
Qed.
