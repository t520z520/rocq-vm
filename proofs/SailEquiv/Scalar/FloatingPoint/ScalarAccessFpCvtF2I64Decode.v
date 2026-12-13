(** * Shared 64-bit F2I decoder guard and field-prelude lemmas *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps MulEquiv_DecodeFull FloatEquiv_Cvt ScalarAccessFpCvtF2I ScalarAccessFpCvtF2IEncoding
  ScalarAccessFpCvtF2IDecode.

Import ListNotations.
Open Scope Z_scope.

(** The generated XLEN conversion arms check XLEN after reading the rounding
    mode and register fields. On this RV64 model the extra predicate is true. *)
Lemma scalar_fp_f2i_xlen_at_least_64 : (Sail.xlen >=? 64) = true.
Proof. vm_compute. reflexivity. Qed.

Definition scalar_fp_f2i_s_64_guard : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveSingleFPU tt)
    (ST.returnM (Sail.xlen >=? 64)).

Definition scalar_fp_f2i_d_64_guard : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveDoubleFPU tt)
    (ST.returnM (Sail.xlen >=? 64)).

Lemma scalar_fp_f2i_s_64_guard_run fallback s trace :
  sail_run (with_registers fallback) (Sail.haveSingleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) scalar_fp_f2i_s_64_guard s true s guard_trace.
Proof.
  intro Hsingle. unfold scalar_fp_f2i_s_64_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_f2i_xlen_at_least_64. eexists.
  eapply sail_run_bind; [exact Hsingle|constructor].
Qed.

Lemma scalar_fp_f2i_d_64_guard_run fallback s trace :
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) scalar_fp_f2i_d_64_guard s true s guard_trace.
Proof.
  intro Hdouble. unfold scalar_fp_f2i_d_64_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_f2i_xlen_at_least_64. eexists.
  eapply sail_run_bind; [exact Hdouble|constructor].
Qed.

(** D-source conversions to W/UW also check validDoubleRegs on rs1. The Sail
    predicate is always true for this fixed-length register vector. *)
Definition scalar_fp_f2i_d_32_guard (rs1 : freg_id) : ST.M bool :=
  ST.Defs.and_boolM (Sail.haveDoubleFPU tt)
    (ST.returnM (Sail.validDoubleRegs 1
      (vec_of_list_len [Sail.encdec_freg_backwards rs1]))).

Lemma scalar_fp_f2i_valid_double_regs rs1 :
  Sail.validDoubleRegs 1
    (vec_of_list_len [Sail.encdec_freg_backwards rs1]) = true.
Proof. reflexivity. Qed.

Lemma scalar_fp_f2i_d_32_guard_run fallback s rs1 trace :
  sail_run (with_registers fallback) (Sail.haveDoubleFPU tt) s true s trace ->
  exists guard_trace,
    sail_run (with_registers fallback) (scalar_fp_f2i_d_32_guard rs1) s true s guard_trace.
Proof.
  intro Hdouble. unfold scalar_fp_f2i_d_32_guard, ST.Defs.and_boolM.
  rewrite scalar_fp_f2i_valid_double_regs. eexists.
  eapply sail_run_bind; [exact Hdouble|constructor].
Qed.

(** The extra decoder prelude fields are fully determined by the encoded word.
    These equations let the format-specific branch be proved with only the
    final generated XLEN guard left symbolic. *)
Lemma scalar_fp_f2i_64_rm_decodes fmt ifmt rm rd rs1 :
  Sail.encdec_rounding_mode_backwards
    (@subrange_vec_dec 32 (encode_fp_f2i fmt ifmt rm rd rs1) 14 12) = ST.returnM rm.
Proof.
  rewrite sail_slice_funct3, encode_fp_f2i_rm.
  apply fp_f2i_rounding_code_decode.
Qed.

Lemma scalar_fp_f2i_64_rd_decodes fmt ifmt rm rd rs1 :
  Sail.encdec_reg_backwards
    (@subrange_vec_dec 32 (encode_fp_f2i fmt ifmt rm rd rs1) 11 7) =
      ST.returnM (ST.Regidx rd).
Proof.
  rewrite sail_slice_rd, encode_fp_f2i_rd.
  apply MulEquiv_DecodeFull.reg_decoding_id.
Qed.

Lemma scalar_fp_f2i_64_rs1_decodes fmt ifmt rm rd rs1 :
  Sail.encdec_freg_backwards
    (@subrange_vec_dec 32 (encode_fp_f2i fmt ifmt rm rd rs1) 19 15) = ST.Fregidx rs1.
Proof.
  rewrite sail_slice_rs1, encode_fp_f2i_rs1. reflexivity.
Qed.

(** The candidate branch after the generated decoder's prefix has this
    RM/rd prelude.  Once its fields are rewritten, only the real FPU/XLEN
    guard remains to run. *)
Definition scalar_fp_f2i_s64_candidate (ifmt : FpIntFmt) rm rd rs1 : ST.M (option ST.instruction) :=
  ST.Defs.bind
    (Sail.encdec_rounding_mode_backwards
      (@subrange_vec_dec 32 (encode_fp_f2i Fp32 ifmt rm rd rs1) 14 12))
    (fun rm_dec =>
      ST.Defs.bind
        (Sail.encdec_reg_backwards
          (@subrange_vec_dec 32 (encode_fp_f2i Fp32 ifmt rm rd rs1) 11 7))
        (fun rd_dec =>
          ST.Defs.bind scalar_fp_f2i_s_64_guard
            (fun enabled => ST.returnM
              (if enabled then Some
                (ST.F_UN_RM_FX_TYPE_S
                  (Sail.encdec_freg_backwards
                    (@subrange_vec_dec 32 (encode_fp_f2i Fp32 ifmt rm rd rs1) 19 15),
                   rm_dec, rd_dec, vm_f2i_op_S ifmt)) else None)))).

Definition scalar_fp_f2i_d64_candidate (ifmt : FpIntFmt) rm rd rs1 : ST.M (option ST.instruction) :=
  ST.Defs.bind
    (Sail.encdec_rounding_mode_backwards
      (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 14 12))
    (fun rm_dec =>
      ST.Defs.bind
        (Sail.encdec_reg_backwards
          (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 11 7))
        (fun rd_dec =>
          ST.Defs.bind scalar_fp_f2i_d_64_guard
            (fun enabled => ST.returnM
              (if enabled then Some
                (ST.F_UN_RM_FX_TYPE_D
                  (Sail.encdec_freg_backwards
                    (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 19 15),
                   rm_dec, rd_dec, vm_f2i_op_D ifmt)) else None)))).

Theorem scalar_fp_f2i_s64_candidate_runs fallback s ifmt rm rd rs1 tg :
  sail_run (with_registers fallback) scalar_fp_f2i_s_64_guard s true s tg ->
  exists trace, sail_run (with_registers fallback)
    (scalar_fp_f2i_s64_candidate ifmt rm rd rs1) s
    (Some (scalar_fp_f2i_s_sail_instr ifmt rd rs1 rm)) s trace.
Proof.
  intro Hguard.
  unfold scalar_fp_f2i_s64_candidate.
  rewrite scalar_fp_f2i_64_rm_decodes, scalar_fp_f2i_64_rd_decodes,
    scalar_fp_f2i_64_rs1_decodes.
  eexists. eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [exact Hguard|].
  constructor.
Qed.

Theorem scalar_fp_f2i_d64_candidate_runs fallback s ifmt rm rd rs1 tg :
  sail_run (with_registers fallback) scalar_fp_f2i_d_64_guard s true s tg ->
  exists trace, sail_run (with_registers fallback)
    (scalar_fp_f2i_d64_candidate ifmt rm rd rs1) s
    (Some (scalar_fp_f2i_d_sail_instr ifmt rd rs1 rm)) s trace.
Proof.
  intro Hguard.
  unfold scalar_fp_f2i_d64_candidate.
  rewrite scalar_fp_f2i_64_rm_decodes, scalar_fp_f2i_64_rd_decodes,
    scalar_fp_f2i_64_rs1_decodes.
  eexists. eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [exact Hguard|].
  constructor.
Qed.

Definition scalar_fp_f2i_d32_candidate (ifmt : FpIntFmt) rm rd rs1 : ST.M (option ST.instruction) :=
  ST.Defs.bind
    (Sail.encdec_rounding_mode_backwards
      (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 14 12))
    (fun rm_dec =>
      ST.Defs.bind
        (Sail.encdec_reg_backwards
          (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 11 7))
        (fun rd_dec =>
          ST.Defs.bind (scalar_fp_f2i_d_32_guard rs1)
            (fun enabled => ST.returnM
              (if enabled then Some
                (ST.F_UN_RM_FX_TYPE_D
                  (Sail.encdec_freg_backwards
                    (@subrange_vec_dec 32 (encode_fp_f2i Fp64 ifmt rm rd rs1) 19 15),
                   rm_dec, rd_dec, vm_f2i_op_D ifmt)) else None)))).

Theorem scalar_fp_f2i_d32_candidate_runs fallback s ifmt rm rd rs1 tg :
  sail_run (with_registers fallback) (scalar_fp_f2i_d_32_guard rs1) s true s tg ->
  exists trace, sail_run (with_registers fallback)
    (scalar_fp_f2i_d32_candidate ifmt rm rd rs1) s
    (Some (scalar_fp_f2i_d_sail_instr ifmt rd rs1 rm)) s trace.
Proof.
  intro Hguard.
  unfold scalar_fp_f2i_d32_candidate.
  rewrite scalar_fp_f2i_64_rm_decodes, scalar_fp_f2i_64_rd_decodes,
    scalar_fp_f2i_64_rs1_decodes.
  eexists. eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [constructor|].
  eapply sail_run_bind; [exact Hguard|].
  constructor.
Qed.
