From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel FloatEquiv_Op.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** This file proves the instruction bodies of the RV64F/D unary arithmetic
    family [FSQRT].  The Sail state produced by
    [execute_F_UN_RM_FF_TYPE_S]/[_D] is described exactly by
    [fp_accrue_fflags], [fp_write_freg], and [fp_dirty_fd]; the main
    theorems prove the corresponding Sail runs and the destination
    floating-point register relation.

    The only remaining bit-vector fact for [fcsr] is exposed explicitly as
    [Hbridge] in the two main theorems: it is the [update_subrange_vec_dec]
    versus [bv_set_field] identity for the low five fflags bits. *)

Definition fp_sail_sqrt_S (rm : ST.rounding_mode) (x : mword 32) :
    mword 5 * mword 32 :=
  Sail.riscv_f32Sqrt (Sail.encdec_rounding_mode_forwards rm) x.

Definition fp_sail_sqrt_D (rm : ST.rounding_mode) (x : mword 64) :
    mword 5 * mword 64 :=
  Sail.riscv_f64Sqrt (Sail.encdec_rounding_mode_forwards rm) x.

Lemma fp_eval_S_eq h s rd rs1 rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSqrt Fp32 rm_raw rd rs1) =
  Some (let '(fl, r) := fp_sail_sqrt_S rm_sail
          (unbox_f32 (sail_fread s rs1))
        in (fl, box_f32 r)).
Proof.
  cbn [eval_fp_arith_instr fp_sail_sqrt_S]; rewrite Hres; cbn.
  unfold fp_sail_sqrt_S, SailFloatOps; cbn [fp_f32_sqrt].
  rewrite <- Hrmbits, Hrf.
  destruct (Sail.riscv_f32Sqrt (Sail.encdec_rounding_mode_forwards rm_sail)
    (unbox_f32 (sail_fread s rs1))) as [f0 r0].
  reflexivity.
Qed.

Lemma fp_eval_S_pair h s rd rs1 rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_sail_sqrt_S rm_sail (unbox_f32 (sail_fread s rs1)) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSqrt Fp32 rm_raw rd rs1) =
  Some (fl0, box_f32 r0).
Proof.
  rewrite (fp_eval_S_eq h s rd rs1 rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Lemma execute_S_dispatch (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_S (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FSQRT_S)) =
  Sail.execute_F_UN_RM_FF_TYPE_S (ST.Fregidx rs1) rm_in
    (ST.Fregidx rd) ST.FSQRT_S.
Proof. reflexivity. Qed.

Lemma execute_S_shape (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_S (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FSQRT_S)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_sqrt_S rmm x in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_S (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof.
  rewrite execute_S_dispatch.
  unfold Sail.execute_F_UN_RM_FF_TYPE_S.
  reflexivity.
Qed.

Theorem execute_FSQRT_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_sqrt_S rm_sail (unbox_f32 (sail_fread s rs1)) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FF_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, ST.FSQRT_S)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FSqrt Fp32 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_S_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt') as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_S_shape.
    repeat rewrite rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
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
    + apply (fp_eval_S_pair h s rd rs1 rm_raw rm_vm rm_sail fl0 r0
        Hres Hrmbits Hrf Eb).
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

Lemma fp_eval_D_eq h s rd rs1 rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSqrt Fp64 rm_raw rd rs1) =
  Some (let '(fl, r) := fp_sail_sqrt_D rm_sail (sail_fread s rs1)
        in (fl, r)).
Proof.
  cbn [eval_fp_arith_instr fp_sail_sqrt_D]; rewrite Hres; cbn.
  unfold fp_sail_sqrt_D, SailFloatOps; cbn [fp_f64_sqrt].
  rewrite <- Hrmbits, Hrf.
  destruct (Sail.riscv_f64Sqrt (Sail.encdec_rounding_mode_forwards rm_sail)
    (sail_fread s rs1)) as [f0 r0].
  reflexivity.
Qed.

Lemma fp_eval_D_pair h s rd rs1 rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_sail_sqrt_D rm_sail (sail_fread s rs1) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FSqrt Fp64 rm_raw rd rs1) = Some (fl0, r0).
Proof.
  rewrite (fp_eval_D_eq h s rd rs1 rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Lemma execute_D_dispatch (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FSQRT_D)) =
  Sail.execute_F_UN_RM_FF_TYPE_D (ST.Fregidx rs1) rm_in
    (ST.Fregidx rd) ST.FSQRT_D.
Proof. reflexivity. Qed.

Lemma execute_D_shape (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FSQRT_D)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_sqrt_D rmm x in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_D (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof.
  rewrite execute_D_dispatch.
  unfold Sail.execute_F_UN_RM_FF_TYPE_D.
  reflexivity.
Qed.

Theorem execute_FSQRT_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_sqrt_D rm_sail (sail_fread s rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, ST.FSQRT_D)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FSqrt Fp64 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_D_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt') as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_D_shape.
    repeat rewrite rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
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
    + apply (fp_eval_D_pair h s rd rs1 rm_raw rm_vm rm_sail fl0 r0
        Hres Hrmbits Hrf Eb).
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
