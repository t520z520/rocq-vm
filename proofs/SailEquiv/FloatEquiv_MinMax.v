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

(** This file proves the instruction bodies of the RV64F/D minimum/maximum
    family [FMIN/FMAX].  The Sail state produced by
    [execute_F_BIN_F_TYPE_S]/[_D] is described exactly by
    [fp_accrue_fflags], [fp_write_freg], and [fp_dirty_fd]; the main
    theorems prove the corresponding Sail runs and the destination
    floating-point register and [fcsr] relations. *)

Definition fp_sail_op_S (op : FpMinMaxOp) : ST.f_bin_op_f_S :=
  match op with FpMIN => ST.FMIN_S | FpMAX => ST.FMAX_S end.

Definition fp_sail_op_D (op : FpMinMaxOp) : ST.f_bin_f_op_D :=
  match op with FpMIN => ST.FMIN_D | FpMAX => ST.FMAX_D end.

Definition fp_sail_min_S (op : FpMinMaxOp) (x y : mword 32) :
    mword 5 * mword 32 :=
  match op with
  | FpMIN =>
      let '(lt, fl) := Sail.fle_S x y true in
      let r :=
        if andb (Sail.f_is_NaN_S x) (Sail.f_is_NaN_S y) then Sail.canonical_NaN_S tt
        else if Sail.f_is_NaN_S x then y
        else if Sail.f_is_NaN_S y then x
        else if andb (Sail.f_is_neg_zero_S x) (Sail.f_is_pos_zero_S y) then x
        else if andb (Sail.f_is_neg_zero_S y) (Sail.f_is_pos_zero_S x) then y
        else if lt then x else y in
      (fl, r)
  | FpMAX =>
      let '(lt, fl) := Sail.fle_S y x true in
      let r :=
        if andb (Sail.f_is_NaN_S x) (Sail.f_is_NaN_S y) then Sail.canonical_NaN_S tt
        else if Sail.f_is_NaN_S x then y
        else if Sail.f_is_NaN_S y then x
        else if andb (Sail.f_is_neg_zero_S x) (Sail.f_is_pos_zero_S y) then y
        else if andb (Sail.f_is_neg_zero_S y) (Sail.f_is_pos_zero_S x) then x
        else if lt then x else y in
      (fl, r)
  end.

Definition fp_sail_min_D (op : FpMinMaxOp) (x y : mword 64) :
    mword 5 * mword 64 :=
  match op with
  | FpMIN =>
      let '(lt, fl) := Sail.fle_D x y true in
      let r :=
        if andb (Sail.f_is_NaN_D x) (Sail.f_is_NaN_D y) then Sail.canonical_NaN_D tt
        else if Sail.f_is_NaN_D x then y
        else if Sail.f_is_NaN_D y then x
        else if andb (Sail.f_is_neg_zero_D x) (Sail.f_is_pos_zero_D y) then x
        else if andb (Sail.f_is_neg_zero_D y) (Sail.f_is_pos_zero_D x) then y
        else if lt then x else y in
      (fl, r)
  | FpMAX =>
      let '(lt, fl) := Sail.fle_D y x true in
      let r :=
        if andb (Sail.f_is_NaN_D x) (Sail.f_is_NaN_D y) then Sail.canonical_NaN_D tt
        else if Sail.f_is_NaN_D x then y
        else if Sail.f_is_NaN_D y then x
        else if andb (Sail.f_is_neg_zero_D x) (Sail.f_is_pos_zero_D y) then y
        else if andb (Sail.f_is_neg_zero_D y) (Sail.f_is_pos_zero_D x) then x
        else if lt then x else y in
      (fl, r)
  end.

Lemma execute_S_dispatch (rs1 rs2 rd : freg_id) (op : FpMinMaxOp) :
  Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_S op)) =
  Sail.execute_F_BIN_TYPE_F_S (ST.Fregidx rs2) (ST.Fregidx rs1)
    (ST.Fregidx rd) (fp_sail_op_S op).
Proof. reflexivity. Qed.

Lemma execute_S_shape (rs1 rs2 rd : freg_id) (op : FpMinMaxOp) :
  Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_S op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs2)) (fun y =>
    let '(fl, r) := fp_sail_min_S op x y in
    ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
      (Sail.wF_or_X_S (ST.Fregidx rd) r))
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  rewrite execute_S_dispatch.
  unfold Sail.execute_F_BIN_TYPE_F_S.
  destruct op; reflexivity.
Qed.

Lemma execute_D_dispatch (rs1 rs2 rd : freg_id) (op : FpMinMaxOp) :
  Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_D op)) =
  Sail.execute_F_BIN_F_TYPE_D (ST.Fregidx rs2) (ST.Fregidx rs1)
    (ST.Fregidx rd) (fp_sail_op_D op).
Proof. reflexivity. Qed.

Lemma execute_D_shape (rs1 rs2 rd : freg_id) (op : FpMinMaxOp) :
  Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
    ST.Fregidx rd, fp_sail_op_D op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs2)) (fun y =>
    let '(fl, r) := fp_sail_min_D op x y in
    ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
      (Sail.wF_or_X_D (ST.Fregidx rd) r))
      (ST.returnM Sail.RETIRE_SUCCESS))).
Proof.
  rewrite execute_D_dispatch.
  unfold Sail.execute_F_BIN_F_TYPE_D.
  destruct op; reflexivity.
Qed.

(** The [FMIN/FMAX] envelope in [Hart.v] is written directly with the
    [FloatOps] comparison kernel, while the Sail instruction expands the
    comparison inline through [fle_S]/[fle_D].  The main theorems therefore
    carry the kernel-agreement fact [Heval] explicitly; the Sail run and the
    relational effects are proved below. *)

Theorem execute_FMINMAX_S_agrees
  fallback h s rd rs1 rs2 op fl0 r0
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_min_S op
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, r0))
  (Heval : @eval_fp_arith_instr SailFloatOps h
    (I_FMinMax Fp32 op rd rs1 rs2) = Some (fl0, box_f32 r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Fregidx rd, fp_sail_op_S op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FMinMax Fp32 op rd rs1 rs2) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_S_runs fallback s rs2) as [t2 H2].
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
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite wF_or_X_S_shape. exact Hw.
    + cbn. constructor.
  - split.
    + exact Heval.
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

Theorem execute_FMINMAX_D_agrees
  fallback h s rd rs1 rs2 op fl0 r0
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_min_D op (sail_fread s rs1) (sail_fread s rs2) = (fl0, r0))
  (Heval : @eval_fp_arith_instr SailFloatOps h
    (I_FMinMax Fp64 op rd rs1 rs2) = Some (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1,
        ST.Fregidx rd, fp_sail_op_D op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FMinMax Fp64 op rd rs1 rs2) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (fp_rF_D_runs fallback s rs2) as [t2 H2].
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
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs2)); [exact H2 |].
    cbn beta.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * rewrite wF_or_X_D_shape. exact Hw.
    + cbn. constructor.
  - split.
    + exact Heval.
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
