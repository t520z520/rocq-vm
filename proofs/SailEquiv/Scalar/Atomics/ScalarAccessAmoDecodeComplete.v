(** * A source-decoded AMO supplies its symbolic word and generated decoder *)
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge
  AmoEquivRam ScalarAccessAmoEncoding ScalarAccessAmoSailDecode
  ScalarAccessAtomicEncodingCoverage ScalarAccessAtomicDecodeOpcode.

Theorem scalar_decoded_amo_is_symbolic raw aw op aq rl rd rs1 rs2 :
  decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  raw = scalar_amo_word aw op aq rl rs1 rs2 rd.
Proof.
  intro Hdecode. symmetry.
  exact (scalar_decoded_amo_word raw aw op aq rl rd rs1 rs2
    (scalar_decoded_amo_opcode raw aw op aq rl rd rs1 rs2 Hdecode) Hdecode).
Qed.

Corollary scalar_amo_decode_from_source raw aw op aq rl rd rs1 rs2 :
  decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  Sail.ext_decode raw =
    ST.returnM (ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2,
      ST.Regidx rs1, sail_amo_width aw, ST.Regidx rd)).
Proof.
  intro Hdecode.
  rewrite (scalar_decoded_amo_is_symbolic raw aw op aq rl rd rs1 rs2 Hdecode).
  apply sail_decode_amo_symbolic.
Qed.
