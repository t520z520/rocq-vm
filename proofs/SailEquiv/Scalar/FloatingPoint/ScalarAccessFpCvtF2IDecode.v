(** * Generated FCVT.F-to-X decoder guard adapter *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  ScalarAccessFpCvtF2I ScalarAccessFpCvtF2IEncoding.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_fp_f2i_s_decoder_shape fmt ifmt rm rd rs1 : Prop :=
  let ins := scalar_fp_f2i_s_sail_instr fmt rd rs1 rm in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_f2i Fp32 ifmt rm rd rs1) =
      ST.Defs.bind
        (ST.Defs.bind (Sail.haveSingleFPU tt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

Definition scalar_fp_f2i_d_decoder_shape fmt ifmt rm rd rs1 : Prop :=
  let ins := scalar_fp_f2i_d_sail_instr fmt rd rs1 rm in
  exists next : option ST.instruction -> ST.M ST.instruction,
    Sail.ext_decode (encode_fp_f2i Fp64 ifmt rm rd rs1) =
      ST.Defs.bind
        (ST.Defs.bind (Sail.haveDoubleFPU tt)
          (fun enabled => ST.returnM (if enabled then Some ins else None))) next /\
    next (Some ins) = ST.returnM ins.

(** Once the generated decoder prefix has selected the FCVT candidate, the
    final run is exactly its format-specific enable check and return. *)
Theorem sail_decode_fp_f2i_s_from_guard fallback s fmt ifmt rm rd rs1 trace :
  scalar_fp_f2i_s_decoder_shape fmt ifmt rm rd rs1 ->
  sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_f2i Fp32 ifmt rm rd rs1)) s
      (scalar_fp_f2i_s_sail_instr fmt rd rs1 rm) s decode_trace.
Proof.
  intros (next & Hshape & Hnext) Hguard.
  rewrite Hshape. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hnext. constructor.
Qed.

Theorem sail_decode_fp_f2i_d_from_guard fallback s fmt ifmt rm rd rs1 trace :
  scalar_fp_f2i_d_decoder_shape fmt ifmt rm rd rs1 ->
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists decode_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_fp_f2i Fp64 ifmt rm rd rs1)) s
      (scalar_fp_f2i_d_sail_instr fmt rd rs1 rm) s decode_trace.
Proof.
  intros (next & Hshape & Hnext) Hguard.
  rewrite Hshape. eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hguard|constructor].
  - rewrite Hnext. constructor.
Qed.

Lemma fp_f2i_rounding_code_decode rm :
  Sail.encdec_rounding_mode_backwards (Sail.encdec_rounding_mode_forwards rm) = ST.returnM rm.
Proof. destruct rm; reflexivity. Qed.
