From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix ScalarAccessBoardFenceIGeneratedPrefix288.

Definition scalar_fencei_decoder_prefix_304 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_288 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_320 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_304 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_336 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_320 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.

Definition scalar_fencei_decoder_prefix_352 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_336 raw fields;
    destruct fields as [opcode funct];
    do 16 (scalar_fencei_decoder_peel raw opcode funct);
    reflexivity).
Defined.
