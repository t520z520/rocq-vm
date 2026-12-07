From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessCsrDecodeRawPrefix.

From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVMProofs.SailEquiv Require Import MulEquiv_DecodeFull.
Open Scope Z_scope.

Ltac scalar_csr_decoder_peel_system raw Hopcode Hfunct_zero Hfunct_four :=
  lazymatch goal with
  | |- ST.Defs.bind (if @eq_vec ?width ?word ?literal then ?yes else ?no) ?k = _ =>
      constr_eq word raw;
      let literal := constr:(literal : word32) in
      let H := fresh "Hliteral" in
      assert (H : @eq_vec width raw literal = false) by (
        let Hcode := fresh "Hcode" in
        first [assert (Hcode : bv_extract 12 3 literal = Z_to_bv 3 0) by (apply bv_eq; vm_compute; reflexivity);
                 exact (ScalarAccessCsrDecodeRawPrefix.csr_raw_word_funct_diff raw literal
                   (Z_to_bv 3 0) Hfunct_zero Hcode)
              | assert (Hcode : bv_extract 12 3 literal = Z_to_bv 3 4) by (apply bv_eq; vm_compute; reflexivity);
                 exact (ScalarAccessCsrDecodeRawPrefix.csr_raw_word_funct_diff raw literal
                   (Z_to_bv 3 4) Hfunct_four Hcode)]);
      refine (eq_trans (MulEquiv_DecodeFull.peel_false_chain _ yes no k H) _);
      try (etransitivity; [apply MulEquiv_DecodeFull.step_none_left |])
  end.

Ltac scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four :=
  first [ scalar_csr_decoder_peel_system raw Hopcode Hfunct_zero Hfunct_four
        | scalar_csr_decoder_peel raw Hopcode Hfunct_zero Hfunct_four ].

Definition scalar_csr_raw_decoder_prefix_48 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_32 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_64 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_48 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_80 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_64 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.

Definition scalar_csr_raw_decoder_prefix_96 (raw : word32) (Hword : scalar_csr_raw_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_csr_raw_decoder_prefix_80 raw Hword;
    destruct Hword as (Hopcode & Hfunct_zero & Hfunct_four);
    do 16 (scalar_csr_decoder_peel_all raw Hopcode Hfunct_zero Hfunct_four);
    reflexivity).
Defined.
