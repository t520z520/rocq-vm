From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix
  ScalarAccessBoardFenceIGeneratedPrefix352.

Definition scalar_fencei_decoder_prefix_368 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_352 raw fields;
    destruct fields as [opcode funct];
    do 15 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.
