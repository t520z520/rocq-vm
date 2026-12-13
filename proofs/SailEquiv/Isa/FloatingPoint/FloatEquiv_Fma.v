From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude Bitfield FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel
  FloatEquiv_Op FloatEquiv_Sgnj.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** This file proves the instruction bodies of the RV64F/D fused
    multiply-add family [FMADD/FMSUB/FNMSUB/FNMADD].  The Sail state
    produced by [execute_F_MADD_TYPE_S]/[_D] is described by
    [fp_accrue_fflags], [fp_write_freg], and [fp_dirty_fd].  The only
    operation not already shared with [FloatEquiv_Op] is Sail's
    [negate_S]/[negate_D] sign flip; we identify it with the handwritten
    [negate_f32]/[negate_f64].

    As with [FloatEquiv_Op], these results are instruction-body results:
    they relate the decoded Sail execution and the pure handwritten FP
    evaluator, not a fetch-to-retire macro step. *)

(** ** Sign negation bridge

    [Sail.negate_S] splits the word into sign/exponent/mantissa, flips the
    sign bit, and re-concatenates.  [FloatEquiv_Sgnj] already exposes the
    needed bit-level reconstruction lemma [fmake_sign_low].  Here we only
    need to identify the boolean condition that chooses the new sign. *)

Lemma fma_if_eq_vec_sign (b : bool) :
  (if @eq_vec 1 (bool_to_bv 1 b) ('b"0") then ('b"1") else ('b"0"))
  = bool_to_bv 1 (negb b).
Proof.
  destruct b; vm_compute; reflexivity.
Qed.

Lemma fma_negate_S_eq (x : mword 32) :
  Sail.negate_S x = negate_f32 x.
Proof.
  unfold negate_f32, f32_sign.
  cbn [Sail.negate_S Sail.fsplit_S].
  rewrite sail_sign_31_word, fma_if_eq_vec_sign.
  apply fmake_sign_low.
Qed.

Lemma fma_negate_D_eq (x : mword 64) :
  Sail.negate_D x = negate_f64 x.
Proof.
  unfold negate_f64, f64_sign.
  cbn [Sail.negate_D Sail.fsplit_D].
  rewrite sail_sign_63_word, fma_if_eq_vec_sign.
  apply fmake_sign_low64.
Qed.

(** ** Single precision *)

Definition fp_sail_fma_op_S (op : FpFmaOp) : ST.f_madd_op_S :=
  match op with
  | FmaMADD  => ST.FMADD_S
  | FmaMSUB  => ST.FMSUB_S
  | FmaNMSUB => ST.FNMSUB_S
  | FmaNMADD => ST.FNMADD_S
  end.

Definition fp_sail_fma_S (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 32) : mword 5 * mword 32 :=
  match op with
  | FmaMADD  =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm) x y z
  | FmaMSUB  =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        x y (Sail.negate_S z)
  | FmaNMSUB =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (Sail.negate_S x) y z
  | FmaNMADD =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (Sail.negate_S x) y (Sail.negate_S z)
  end.

Definition fp_hart_fma_S (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 32) : mword 5 * mword 32 :=
  match op with
  | FmaMADD  =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm) x y z
  | FmaMSUB  =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        x y (negate_f32 z)
  | FmaNMSUB =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f32 x) y z
  | FmaNMADD =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f32 x) y (negate_f32 z)
  end.

Lemma fp_sail_fma_S_hart (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 32) :
  fp_sail_fma_S op rm x y z = fp_hart_fma_S op rm x y z.
Proof.
  destruct op; cbn [fp_sail_fma_S fp_hart_fma_S].
  - reflexivity.
  - apply (f_equal (fun w =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm) x y w)).
    apply fma_negate_S_eq.
  - apply (f_equal (fun w =>
      Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm) w y z)).
    apply fma_negate_S_eq.
  - transitivity
      (Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f32 x) y (Sail.negate_S z)).
    + apply (f_equal (fun w =>
        Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
          w y (Sail.negate_S z))).
      apply fma_negate_S_eq.
    + apply (f_equal (fun w =>
        Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm)
          (negate_f32 x) y w)).
      apply fma_negate_S_eq.
Qed.

Lemma execute_FMA_S_dispatch (rs1 rs2 rs3 rd : freg_id)
    (rm_in : ST.rounding_mode) (op : FpFmaOp) :
  Sail.execute (ST.F_MADD_TYPE_S (ST.Fregidx rs3, ST.Fregidx rs2,
    ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_S op)) =
  Sail.execute_F_MADD_TYPE_S (ST.Fregidx rs3) (ST.Fregidx rs2)
    (ST.Fregidx rs1) rm_in (ST.Fregidx rd) (fp_sail_fma_op_S op).
Proof. reflexivity. Qed.

Lemma execute_FMA_S_shape (rs1 rs2 rs3 rd : freg_id)
    (rm_in : ST.rounding_mode) (op : FpFmaOp) :
  Sail.execute (ST.F_MADD_TYPE_S (ST.Fregidx rs3, ST.Fregidx rs2,
    ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_S op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs2)) (fun y =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs3)) (fun z =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_fma_S op rmm x y z in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_S (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)))).
Proof.
  rewrite execute_FMA_S_dispatch.
  unfold Sail.execute_F_MADD_TYPE_S.
  destruct op; reflexivity.
Qed.

Lemma fp_eval_fma_S_eq h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FFma Fp32 op rm_raw rd rs1 rs2 rs3) =
  Some (let '(fl, r) := fp_hart_fma_S op rm_sail
          (unbox_f32 (sail_fread s rs1))
          (unbox_f32 (sail_fread s rs2))
          (unbox_f32 (sail_fread s rs3))
        in (fl, box_f32 r)).
Proof.
  destruct op.
  - cbn [eval_fp_arith_instr fp_hart_fma_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))
      (unbox_f32 (sail_fread s rs3))) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))
      (negate_f32 (unbox_f32 (sail_fread s rs3)))) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (negate_f32 (unbox_f32 (sail_fread s rs1)))
      (unbox_f32 (sail_fread s rs2)) (unbox_f32 (sail_fread s rs3))) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (negate_f32 (unbox_f32 (sail_fread s rs1)))
      (unbox_f32 (sail_fread s rs2))
      (negate_f32 (unbox_f32 (sail_fread s rs3)))) as [f0 r0].
    reflexivity.
Qed.

Lemma fp_eval_fma_S_pair h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_hart_fma_S op rm_sail
      (unbox_f32 (sail_fread s rs1))
      (unbox_f32 (sail_fread s rs2))
      (unbox_f32 (sail_fread s rs3)) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FFma Fp32 op rm_raw rd rs1 rs2 rs3) = Some (fl0, box_f32 r0).
Proof.
  rewrite (fp_eval_fma_S_eq h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Theorem execute_F_MADD_TYPE_S_agrees
  fallback h s rd rs1 rs2 rs3 op rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_fma_S op rm_sail
    (unbox_f32 (sail_fread s rs1))
    (unbox_f32 (sail_fread s rs2))
    (unbox_f32 (sail_fread s rs3)) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_MADD_TYPE_S (ST.Fregidx rs3, ST.Fregidx rs2,
        ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_S op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FFma Fp32 op rm_raw rd rs1 rs2 rs3) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_S_runs fallback s rs2) as [t2 H2].
  destruct (fp_rF_S_runs fallback s rs3) as [t3 H3].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_S_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt') as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  assert (Eb_hart : fp_hart_fma_S op rm_sail
    (unbox_f32 (sail_fread s rs1))
    (unbox_f32 (sail_fread s rs2))
    (unbox_f32 (sail_fread s rs3)) = (fl0, r0)).
  { exact (eq_trans (eq_sym (fp_sail_fma_S_hart op rm_sail
      (unbox_f32 (sail_fread s rs1))
      (unbox_f32 (sail_fread s rs2))
      (unbox_f32 (sail_fread s rs3)))) Eb). }
  eexists.
  split.
  - rewrite execute_FMA_S_shape.
    repeat rewrite rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs3)); [exact H3 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite wF_or_X_S_shape. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_fma_S_pair h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
        fl0 r0 Hres Hrmbits Hrf Eb_hart).
    + split.
      * apply R_fregs_set_csr.
        apply R_fregs_dirty.
        eapply R_fregs_write.
        apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0 R_fcsr_accrue_bridge_holds Hfcsr).
Qed.

(** ** Double precision *)

Definition fp_sail_fma_op_D (op : FpFmaOp) : ST.f_madd_op_D :=
  match op with
  | FmaMADD  => ST.FMADD_D
  | FmaMSUB  => ST.FMSUB_D
  | FmaNMSUB => ST.FNMSUB_D
  | FmaNMADD => ST.FNMADD_D
  end.

Definition fp_sail_fma_D (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 64) : mword 5 * mword 64 :=
  match op with
  | FmaMADD  =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm) x y z
  | FmaMSUB  =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        x y (Sail.negate_D z)
  | FmaNMSUB =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (Sail.negate_D x) y z
  | FmaNMADD =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (Sail.negate_D x) y (Sail.negate_D z)
  end.

Definition fp_hart_fma_D (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 64) : mword 5 * mword 64 :=
  match op with
  | FmaMADD  =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm) x y z
  | FmaMSUB  =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        x y (negate_f64 z)
  | FmaNMSUB =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f64 x) y z
  | FmaNMADD =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f64 x) y (negate_f64 z)
  end.

Lemma fp_sail_fma_D_hart (op : FpFmaOp) (rm : ST.rounding_mode)
    (x y z : mword 64) :
  fp_sail_fma_D op rm x y z = fp_hart_fma_D op rm x y z.
Proof.
  destruct op; cbn [fp_sail_fma_D fp_hart_fma_D].
  - reflexivity.
  - apply (f_equal (fun w =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm) x y w)).
    apply fma_negate_D_eq.
  - apply (f_equal (fun w =>
      Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm) w y z)).
    apply fma_negate_D_eq.
  - transitivity
      (Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
        (negate_f64 x) y (Sail.negate_D z)).
    + apply (f_equal (fun w =>
        Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
          w y (Sail.negate_D z))).
      apply fma_negate_D_eq.
    + apply (f_equal (fun w =>
        Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm)
          (negate_f64 x) y w)).
      apply fma_negate_D_eq.
Qed.

Lemma execute_FMA_D_dispatch (rs1 rs2 rs3 rd : freg_id)
    (rm_in : ST.rounding_mode) (op : FpFmaOp) :
  Sail.execute (ST.F_MADD_TYPE_D (ST.Fregidx rs3, ST.Fregidx rs2,
    ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_D op)) =
  Sail.execute_F_MADD_TYPE_D (ST.Fregidx rs3) (ST.Fregidx rs2)
    (ST.Fregidx rs1) rm_in (ST.Fregidx rd) (fp_sail_fma_op_D op).
Proof. reflexivity. Qed.

Lemma execute_FMA_D_shape (rs1 rs2 rs3 rd : freg_id)
    (rm_in : ST.rounding_mode) (op : FpFmaOp) :
  Sail.execute (ST.F_MADD_TYPE_D (ST.Fregidx rs3, ST.Fregidx rs2,
    ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_D op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs2)) (fun y =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs3)) (fun z =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_fma_D op rmm x y z in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_D (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)))).
Proof.
  rewrite execute_FMA_D_dispatch.
  unfold Sail.execute_F_MADD_TYPE_D.
  destruct op; reflexivity.
Qed.

Lemma fp_eval_fma_D_eq h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FFma Fp64 op rm_raw rd rs1 rs2 rs3) =
  Some (let '(fl, r) := fp_hart_fma_D op rm_sail
          (sail_fread s rs1) (sail_fread s rs2) (sail_fread s rs3)
        in (fl, r)).
Proof.
  destruct op.
  - cbn [eval_fp_arith_instr fp_hart_fma_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2) (sail_fread s rs3)) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2)
      (negate_f64 (sail_fread s rs3))) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (negate_f64 (sail_fread s rs1)) (sail_fread s rs2)
      (sail_fread s rs3)) as [f0 r0].
    reflexivity.
  - cbn [eval_fp_arith_instr fp_hart_fma_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_muladd].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64MulAdd (Sail.encdec_rounding_mode_forwards rm_sail)
      (negate_f64 (sail_fread s rs1)) (sail_fread s rs2)
      (negate_f64 (sail_fread s rs3))) as [f0 r0].
    reflexivity.
Qed.

Lemma fp_eval_fma_D_pair h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_hart_fma_D op rm_sail (sail_fread s rs1) (sail_fread s rs2)
      (sail_fread s rs3) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FFma Fp64 op rm_raw rd rs1 rs2 rs3) = Some (fl0, r0).
Proof.
  rewrite (fp_eval_fma_D_eq h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Theorem execute_F_MADD_TYPE_D_agrees
  fallback h s rd rs1 rs2 rs3 op rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_fma_D op rm_sail (sail_fread s rs1) (sail_fread s rs2)
    (sail_fread s rs3) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_MADD_TYPE_D (ST.Fregidx rs3, ST.Fregidx rs2,
        ST.Fregidx rs1, rm_in, ST.Fregidx rd, fp_sail_fma_op_D op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FFma Fp64 op rm_raw rd rs1 rs2 rs3) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_D_runs fallback s rs2) as [t2 H2].
  destruct (fp_rF_D_runs fallback s rs3) as [t3 H3].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_D_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt') as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  assert (Eb_hart : fp_hart_fma_D op rm_sail (sail_fread s rs1)
    (sail_fread s rs2) (sail_fread s rs3) = (fl0, r0)).
  { exact (eq_trans (eq_sym (fp_sail_fma_D_hart op rm_sail
      (sail_fread s rs1) (sail_fread s rs2) (sail_fread s rs3))) Eb). }
  eexists.
  split.
  - rewrite execute_FMA_D_shape.
    repeat rewrite rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs3)); [exact H3 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite wF_or_X_D_shape. exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_fma_D_pair h s rd rs1 rs2 rs3 op rm_raw rm_vm rm_sail
        fl0 r0 Hres Hrmbits Hrf Eb_hart).
    + split.
      * apply R_fregs_set_csr.
        apply R_fregs_dirty.
        eapply R_fregs_write.
        apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0 R_fcsr_accrue_bridge_holds Hfcsr).
Qed.
