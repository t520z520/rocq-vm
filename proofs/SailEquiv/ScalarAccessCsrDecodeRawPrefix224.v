From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCsrDecodeRawPrefix ScalarAccessCsrDecodeRawPrefix96 ScalarAccessCsrDecodeRawPrefix160.

Definition scalar_csr_raw_decoder_prefix_176 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_160 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_192 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_176 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_208 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_192 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_224 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_208 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.
