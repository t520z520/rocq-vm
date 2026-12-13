From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix.

Definition scalar_fencei_decoder_prefix_48 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_32 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_64 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_48 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_80 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_64 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_96 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_80 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.
