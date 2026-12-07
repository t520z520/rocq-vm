(** * Remaining checked prefix for decoding FCVT.L.D and FCVT.LU.D *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessFpSignDecode ScalarAccessFpCvtF2IEncoding
  ScalarAccessFpCvtF2ILongPrefix ScalarAccessFpCvtF2IDoubleLongPrefix.

Open Scope Z_scope.

(** Keep the checked prefix proofs opaque while exposing their residual
    programs for the next chunk of the generated opcode decoder. *)
Local Definition scalar_fp_f2i_d_long_tail1 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_long_checked_prefix unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_d_long_checked_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_f2i_long_peel_false)); reflexivity).
Defined.

Local Ltac scalar_fp_f2i_d_long_reduce_prefix :=
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_d_long_tail1 scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.

Local Definition scalar_fp_f2i_d_long_tail2 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_long_tail1 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (scalar_fp_f2i_d_long_reduce_prefix;
    do 16 (try (scalar_f2i_long_peel_false)); reflexivity).
Defined.

Local Definition scalar_fp_f2i_d_long_tail3 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_long_tail2 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_d_long_tail2 scalar_fp_f2i_d_long_tail1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_f2i_long_peel_false)); reflexivity).
Defined.

Local Definition scalar_fp_f2i_d_long_tail4 unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_long_tail3 unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  abstract (
    lazymatch goal with
    | |- ?left = ?right =>
        let residual := eval lazy beta iota zeta delta
          [scalar_fp_f2i_d_long_tail3 scalar_fp_f2i_d_long_tail2 scalar_fp_f2i_d_long_tail1
           scalar_fp_common_decoder_prefix proj1_sig] in left in
        change (residual = right)
    end;
    do 16 (try (scalar_f2i_long_peel_false)); reflexivity).
Defined.

Definition scalar_fp_f2i_d_long_checked_tail unsigned rm rd rs1 :
  {rest : ST.M ST.instruction |
    proj1_sig (scalar_fp_f2i_d_long_checked_prefix unsigned rm rd rs1) = rest}.
Proof.
  eexists.
  rewrite (proj2_sig (scalar_fp_f2i_d_long_tail1 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_d_long_tail2 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_d_long_tail3 unsigned rm rd rs1)),
    (proj2_sig (scalar_fp_f2i_d_long_tail4 unsigned rm rd rs1)).
  lazymatch goal with
  | |- ?left = ?right =>
      let residual := eval lazy beta iota zeta delta
        [scalar_fp_f2i_d_long_tail4 scalar_fp_f2i_d_long_tail3
         scalar_fp_f2i_d_long_tail2 scalar_fp_f2i_d_long_tail1
         scalar_fp_common_decoder_prefix proj1_sig] in left in
      change (residual = right)
  end.
  reflexivity.
Defined.
