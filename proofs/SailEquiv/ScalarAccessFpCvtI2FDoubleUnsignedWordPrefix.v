(** * Shared checked prefix for decoding FCVT.D.WU *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessFpSignDecode ScalarAccessFpCvtI2FDecode ScalarAccessFpCvtToFEncoding.

Open Scope Z_scope.

(** Keep the checked prefix proofs opaque while exposing their residual
    programs for the next chunk of the generated opcode decoder. *)
Local Definition scalar_fp_i2f_d_wu_prefix1 rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_i2f Fp64 FmtU32 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (scalar_i2f_use_common_prefix;
    do 16 (try (scalar_i2f_peel_false scalar_i2f_opcode)); reflexivity).
Defined.

Local Ltac scalar_fp_i2f_d_wu_reduce_prefix :=
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_i2f_d_wu_prefix1 scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Definition scalar_fp_i2f_d_wu_prefix2 rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_i2f_d_wu_prefix1 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (scalar_fp_i2f_d_wu_reduce_prefix;
    do 16 (try (scalar_i2f_peel_false scalar_i2f_opcode)); reflexivity).
Defined.

Local Definition scalar_fp_i2f_d_wu_prefix3 rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_i2f_d_wu_prefix2 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_i2f_d_wu_prefix2 scalar_fp_i2f_d_wu_prefix1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_i2f_peel_false scalar_i2f_opcode)); reflexivity).
Defined.

Local Definition scalar_fp_i2f_d_wu_prefix4 rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_i2f_d_wu_prefix3 rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_i2f_d_wu_prefix3 scalar_fp_i2f_d_wu_prefix2 scalar_fp_i2f_d_wu_prefix1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_i2f_peel_false scalar_i2f_opcode)); reflexivity).
Defined.

Definition scalar_fp_i2f_d_wu_checked_prefix rm rd rs1 :
  {rest : ST.M ST.instruction |
    Sail.ext_decode (encode_fp_i2f Fp64 FmtU32 rm rd rs1) = rest}.
Proof.
  eexists.
  rewrite (proj2_sig (scalar_fp_i2f_d_wu_prefix1 rm rd rs1)),
    (proj2_sig (scalar_fp_i2f_d_wu_prefix2 rm rd rs1)),
    (proj2_sig (scalar_fp_i2f_d_wu_prefix3 rm rd rs1)),
    (proj2_sig (scalar_fp_i2f_d_wu_prefix4 rm rd rs1)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_i2f_d_wu_prefix4 scalar_fp_i2f_d_wu_prefix3
         scalar_fp_i2f_d_wu_prefix2 scalar_fp_i2f_d_wu_prefix1
         scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  reflexivity.
Defined.
