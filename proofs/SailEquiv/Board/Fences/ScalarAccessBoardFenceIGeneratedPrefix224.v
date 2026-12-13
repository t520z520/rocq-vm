From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix ScalarAccessBoardFenceIGeneratedPrefix160.

Definition scalar_fencei_decoder_prefix_176 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_160 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_192 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_176 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_208 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_192 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_224 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_208 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.
