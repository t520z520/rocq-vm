From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCsrDecodeRawPrefix ScalarAccessCsrDecodeRawPrefix96 ScalarAccessCsrDecodeRawPrefix288.

Definition scalar_csr_raw_decoder_prefix_304 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_288 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_320 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_304 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_336 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_320 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_352 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_336 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.
