From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude SailWordOps FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel
  FloatEquiv_Op FloatEquiv_Unary FloatEquiv_CmpClass.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** This file proves the instruction bodies of the RV64F/D floating-point
    conversion family [FCVT]:

    - float -> integer: [FCVT.W.S], [FCVT.WU.S], [FCVT.L.S], [FCVT.LU.S] and
      the [D] variants;
    - integer -> float: [FCVT.S.W], [FCVT.S.WU], [FCVT.S.L], [FCVT.S.LU] and
      the [D] variants;
    - float <-> float: [FCVT.S.D] and [FCVT.D.S].

    The Sail model implements the integer conversions with
    [execute_F_UN_RM_FX_TYPE_S]/[_D] and [execute_F_UN_RM_XF_TYPE_S]/[_D],
    while the float/float pair lives in [execute_F_UN_RM_FF_TYPE_D].  The
    theorems below package the corresponding Sail run, the VM evaluation
    result, and the destination registers and [fcsr] relations. *)

(* ------------------------------------------------------------------ *)
(* Bit-level helpers                                                   *)
(* ------------------------------------------------------------------ *)

Lemma cvt_sext32_64 (x : word32) :
  @Sail.sign_extend' 32 64 x = sext64 x.
Proof. reflexivity. Qed.

Lemma cvt_sext64_64 (x : word64) :
  @Sail.sign_extend' 64 64 x = x.
Proof.
  unfold Sail.sign_extend', SailStdpp.Operators_mwords.sign_extend,
    SailStdpp.Operators_mwords.exts_vec, MachineWord.sign_extend.
  apply bv_sign_extend_idemp.
Qed.

Lemma cvt_subrange_full64 (v : word64) :
  @subrange_vec_dec 64 v 63 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

(* ------------------------------------------------------------------ *)
(* Float -> integer                                                    *)
(* ------------------------------------------------------------------ *)

Definition vm_f2i_op_S (fmt : FpIntFmt) : ST.f_un_rm_fx_op_S :=
  match fmt with
  | FmtI32 => ST.FCVT_W_S
  | FmtU32 => ST.FCVT_WU_S
  | FmtI64 => ST.FCVT_L_S
  | FmtU64 => ST.FCVT_LU_S
  end.

Definition vm_f2i_op_D (fmt : FpIntFmt) : ST.f_un_rm_fx_op_D :=
  match fmt with
  | FmtI32 => ST.FCVT_W_D
  | FmtU32 => ST.FCVT_WU_D
  | FmtI64 => ST.FCVT_L_D
  | FmtU64 => ST.FCVT_LU_D
  end.

Definition vm_f2i_S (fmt : FpIntFmt) (rm : RoundingMode) (x : word32) :
    fp_flags * word64 :=
  match fmt with
  | FmtI32 => let '(fl, r) := Sail.riscv_f32ToI32 (rm_to_bv rm) x in
              (fl, sext64 r)
  | FmtU32 => let '(fl, r) := Sail.riscv_f32ToUi32 (rm_to_bv rm) x in
              (fl, sext64 r)
  | FmtI64 => Sail.riscv_f32ToI64 (rm_to_bv rm) x
  | FmtU64 => Sail.riscv_f32ToUi64 (rm_to_bv rm) x
  end.

Definition vm_f2i_D (fmt : FpIntFmt) (rm : RoundingMode) (x : word64) :
    fp_flags * word64 :=
  match fmt with
  | FmtI32 => let '(fl, r) := Sail.riscv_f64ToI32 (rm_to_bv rm) x in
              (fl, sext64 r)
  | FmtU32 => let '(fl, r) := Sail.riscv_f64ToUi32 (rm_to_bv rm) x in
              (fl, sext64 r)
  | FmtI64 => Sail.riscv_f64ToI64 (rm_to_bv rm) x
  | FmtU64 => Sail.riscv_f64ToUi64 (rm_to_bv rm) x
  end.

Definition fp_sail_f2i_S (op : ST.f_un_rm_fx_op_S) (rm : ST.rounding_mode)
    (x : word32) : fp_flags * word64 :=
  match op with
  | ST.FCVT_W_S =>
      let '(fl, r) := Sail.riscv_f32ToI32
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 32 64 r)
  | ST.FCVT_WU_S =>
      let '(fl, r) := Sail.riscv_f32ToUi32
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 32 64 r)
  | ST.FCVT_L_S =>
      let '(fl, r) := Sail.riscv_f32ToI64
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 64 64 r)
  | ST.FCVT_LU_S =>
      let '(fl, r) := Sail.riscv_f32ToUi64
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 64 64 r)
  end.

Definition fp_sail_f2i_D (op : ST.f_un_rm_fx_op_D) (rm : ST.rounding_mode)
    (x : word64) : fp_flags * word64 :=
  match op with
  | ST.FCVT_W_D =>
      let '(fl, r) := Sail.riscv_f64ToI32
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 32 64 r)
  | ST.FCVT_WU_D =>
      let '(fl, r) := Sail.riscv_f64ToUi32
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 32 64 r)
  | ST.FCVT_L_D =>
      let '(fl, r) := Sail.riscv_f64ToI64
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 64 64 r)
  | ST.FCVT_LU_D =>
      let '(fl, r) := Sail.riscv_f64ToUi64
        (Sail.encdec_rounding_mode_forwards rm) x in
      (fl, @Sail.sign_extend' 64 64 r)
  end.

(* Continuation-passing form used by the Sail execution shapes.  Splitting the
   pair produced by [fp_sail_f2i_S] before handing it to the continuation makes
   the shape definitionally equal to the generated [execute_F_UN_RM_FX_TYPE_*]
   bodies. *)
Definition fp_sail_f2i_S_k {A} (op : ST.f_un_rm_fx_op_S)
    (rm : ST.rounding_mode) (x : word32)
    (k : fp_flags -> word64 -> ST.M A) : ST.M A :=
  match op with
  | ST.FCVT_W_S =>
      let '(fl, r) := Sail.riscv_f32ToI32
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 32 64 r)
  | ST.FCVT_WU_S =>
      let '(fl, r) := Sail.riscv_f32ToUi32
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 32 64 r)
  | ST.FCVT_L_S =>
      let '(fl, r) := Sail.riscv_f32ToI64
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 64 64 r)
  | ST.FCVT_LU_S =>
      let '(fl, r) := Sail.riscv_f32ToUi64
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 64 64 r)
  end.

Definition fp_sail_f2i_D_k {A} (op : ST.f_un_rm_fx_op_D)
    (rm : ST.rounding_mode) (x : word64)
    (k : fp_flags -> word64 -> ST.M A) : ST.M A :=
  match op with
  | ST.FCVT_W_D =>
      let '(fl, r) := Sail.riscv_f64ToI32
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 32 64 r)
  | ST.FCVT_WU_D =>
      let '(fl, r) := Sail.riscv_f64ToUi32
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 32 64 r)
  | ST.FCVT_L_D =>
      let '(fl, r) := Sail.riscv_f64ToI64
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 64 64 r)
  | ST.FCVT_LU_D =>
      let '(fl, r) := Sail.riscv_f64ToUi64
        (Sail.encdec_rounding_mode_forwards rm) x in
      k fl (@Sail.sign_extend' 64 64 r)
  end.

Lemma fp_sail_f2i_S_k_eq {A} (op : ST.f_un_rm_fx_op_S)
    (rm : ST.rounding_mode) (x : word32)
    (k : fp_flags -> word64 -> ST.M A) :
  fp_sail_f2i_S_k op rm x k =
  let '(fl, r) := fp_sail_f2i_S op rm x in k fl r.
Proof.
  destruct op; cbn [fp_sail_f2i_S_k fp_sail_f2i_S];
    destruct (Sail.riscv_f32ToI32
      (Sail.encdec_rounding_mode_forwards rm) x) as [fl r] eqn:E32;
    destruct (Sail.riscv_f32ToUi32
      (Sail.encdec_rounding_mode_forwards rm) x) as [flu ru] eqn:E32u;
    destruct (Sail.riscv_f32ToI64
      (Sail.encdec_rounding_mode_forwards rm) x) as [fl64 r64] eqn:E64;
    destruct (Sail.riscv_f32ToUi64
      (Sail.encdec_rounding_mode_forwards rm) x) as [flu64 ru64] eqn:E64u;
    reflexivity.
Qed.

Lemma fp_sail_f2i_D_k_eq {A} (op : ST.f_un_rm_fx_op_D)
    (rm : ST.rounding_mode) (x : word64)
    (k : fp_flags -> word64 -> ST.M A) :
  fp_sail_f2i_D_k op rm x k =
  let '(fl, r) := fp_sail_f2i_D op rm x in k fl r.
Proof.
  destruct op; cbn [fp_sail_f2i_D_k fp_sail_f2i_D];
    destruct (Sail.riscv_f64ToI32
      (Sail.encdec_rounding_mode_forwards rm) x) as [fl r] eqn:E32;
    destruct (Sail.riscv_f64ToUi32
      (Sail.encdec_rounding_mode_forwards rm) x) as [flu ru] eqn:E32u;
    destruct (Sail.riscv_f64ToI64
      (Sail.encdec_rounding_mode_forwards rm) x) as [fl64 r64] eqn:E64;
    destruct (Sail.riscv_f64ToUi64
      (Sail.encdec_rounding_mode_forwards rm) x) as [flu64 ru64] eqn:E64u;
    reflexivity.
Qed.

Lemma fp_sail_f2i_S_eq (fmt : FpIntFmt) (rm_vm : RoundingMode)
    (rm_sail : ST.rounding_mode) (x : word32)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_f2i_S (vm_f2i_op_S fmt) rm_sail x = vm_f2i_S fmt rm_vm x.
Proof.
  destruct fmt.
  - cbn [vm_f2i_op_S vm_f2i_S fp_sail_f2i_S]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f32ToI32
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext32_64. reflexivity.
  - cbn [vm_f2i_op_S vm_f2i_S fp_sail_f2i_S]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f32ToUi32
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext32_64. reflexivity.
  - cbn [vm_f2i_op_S vm_f2i_S fp_sail_f2i_S]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f32ToI64
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext64_64. reflexivity.
  - cbn [vm_f2i_op_S vm_f2i_S fp_sail_f2i_S]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f32ToUi64
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext64_64. reflexivity.
Qed.

Lemma fp_sail_f2i_D_eq (fmt : FpIntFmt) (rm_vm : RoundingMode)
    (rm_sail : ST.rounding_mode) (x : word64)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_f2i_D (vm_f2i_op_D fmt) rm_sail x = vm_f2i_D fmt rm_vm x.
Proof.
  destruct fmt.
  - cbn [vm_f2i_op_D vm_f2i_D fp_sail_f2i_D]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f64ToI32
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext32_64. reflexivity.
  - cbn [vm_f2i_op_D vm_f2i_D fp_sail_f2i_D]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f64ToUi32
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext32_64. reflexivity.
  - cbn [vm_f2i_op_D vm_f2i_D fp_sail_f2i_D]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f64ToI64
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext64_64. reflexivity.
  - cbn [vm_f2i_op_D vm_f2i_D fp_sail_f2i_D]. rewrite <- Hrmbits.
    destruct (Sail.riscv_f64ToUi64
      (Sail.encdec_rounding_mode_forwards rm_sail) x) as [fl r].
    rewrite cvt_sext64_64. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Integer -> float                                                    *)
(* ------------------------------------------------------------------ *)

Definition vm_i2f_op_S (fmt : FpIntFmt) : ST.f_un_rm_xf_op_S :=
  match fmt with
  | FmtI32 => ST.FCVT_S_W
  | FmtU32 => ST.FCVT_S_WU
  | FmtI64 => ST.FCVT_S_L
  | FmtU64 => ST.FCVT_S_LU
  end.

Definition vm_i2f_op_D (fmt : FpIntFmt) : ST.f_un_rm_xf_op_D :=
  match fmt with
  | FmtI32 => ST.FCVT_D_W
  | FmtU32 => ST.FCVT_D_WU
  | FmtI64 => ST.FCVT_D_L
  | FmtU64 => ST.FCVT_D_LU
  end.

Definition vm_i2f_S (fmt : FpIntFmt) (rm : RoundingMode) (v : word64) :
    fp_flags * word32 :=
  match fmt with
  | FmtI32 => Sail.riscv_i32ToF32 (rm_to_bv rm) (bv_extract 0 32 v)
  | FmtU32 => Sail.riscv_ui32ToF32 (rm_to_bv rm) (bv_extract 0 32 v)
  | FmtI64 => Sail.riscv_i64ToF32 (rm_to_bv rm) v
  | FmtU64 => Sail.riscv_ui64ToF32 (rm_to_bv rm) v
  end.

Definition vm_i2f_D (fmt : FpIntFmt) (rm : RoundingMode) (v : word64) :
    fp_flags * word64 :=
  match fmt with
  | FmtI32 => Sail.riscv_i32ToF64 (rm_to_bv rm) (bv_extract 0 32 v)
  | FmtU32 => Sail.riscv_ui32ToF64 (rm_to_bv rm) (bv_extract 0 32 v)
  | FmtI64 => Sail.riscv_i64ToF64 (rm_to_bv rm) v
  | FmtU64 => Sail.riscv_ui64ToF64 (rm_to_bv rm) v
  end.

Definition fp_sail_i2f_S (op : ST.f_un_rm_xf_op_S) (rm : ST.rounding_mode)
    (v : word64) : fp_flags * word32 :=
  match op with
  | ST.FCVT_S_W =>
      Sail.riscv_i32ToF32 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 31 0)
  | ST.FCVT_S_WU =>
      Sail.riscv_ui32ToF32 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 31 0)
  | ST.FCVT_S_L =>
      Sail.riscv_i64ToF32 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 63 0)
  | ST.FCVT_S_LU =>
      Sail.riscv_ui64ToF32 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 63 0)
  end.

Definition fp_sail_i2f_D (op : ST.f_un_rm_xf_op_D) (rm : ST.rounding_mode)
    (v : word64) : fp_flags * word64 :=
  match op with
  | ST.FCVT_D_W =>
      Sail.riscv_i32ToF64 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 31 0)
  | ST.FCVT_D_WU =>
      Sail.riscv_ui32ToF64 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 31 0)
  | ST.FCVT_D_L =>
      Sail.riscv_i64ToF64 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 63 0)
  | ST.FCVT_D_LU =>
      Sail.riscv_ui64ToF64 (Sail.encdec_rounding_mode_forwards rm)
        (@subrange_vec_dec 64 v 63 0)
  end.

Lemma fp_sail_i2f_S_eq (fmt : FpIntFmt) (rm_vm : RoundingMode)
    (rm_sail : ST.rounding_mode) (v : word64)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_i2f_S (vm_i2f_op_S fmt) rm_sail v = vm_i2f_S fmt rm_vm v.
Proof.
  destruct fmt; cbn [vm_i2f_op_S vm_i2f_S fp_sail_i2f_S];
    rewrite <- Hrmbits;
    rewrite ?(sail_low32 64 v), ?cvt_subrange_full64;
    reflexivity.
Qed.

Lemma fp_sail_i2f_D_eq (fmt : FpIntFmt) (rm_vm : RoundingMode)
    (rm_sail : ST.rounding_mode) (v : word64)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_i2f_D (vm_i2f_op_D fmt) rm_sail v = vm_i2f_D fmt rm_vm v.
Proof.
  destruct fmt; cbn [vm_i2f_op_D vm_i2f_D fp_sail_i2f_D];
    rewrite <- Hrmbits;
    rewrite ?(sail_low32 64 v), ?cvt_subrange_full64;
    reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Float <-> float                                                     *)
(* ------------------------------------------------------------------ *)

Definition vm_SD (rm : RoundingMode) (x : word64) : fp_flags * word32 :=
  Sail.riscv_f64ToF32 (rm_to_bv rm) x.

Definition vm_DS (rm : RoundingMode) (x : word32) : fp_flags * word64 :=
  Sail.riscv_f32ToF64 (rm_to_bv rm) x.

Definition fp_sail_SD (rm : ST.rounding_mode) (x : word64) :
    fp_flags * word32 :=
  Sail.riscv_f64ToF32 (Sail.encdec_rounding_mode_forwards rm) x.

Definition fp_sail_DS (rm : ST.rounding_mode) (x : word32) :
    fp_flags * word64 :=
  Sail.riscv_f32ToF64 (Sail.encdec_rounding_mode_forwards rm) x.

Lemma fp_sail_SD_eq (rm_vm : RoundingMode) (rm_sail : ST.rounding_mode)
    (x : word64)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_SD rm_sail x = vm_SD rm_vm x.
Proof. unfold fp_sail_SD, vm_SD. now rewrite <- Hrmbits. Qed.

Lemma fp_sail_DS_eq (rm_vm : RoundingMode) (rm_sail : ST.rounding_mode)
    (x : word32)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm) :
  fp_sail_DS rm_sail x = vm_DS rm_vm x.
Proof. unfold fp_sail_DS, vm_DS. now rewrite <- Hrmbits. Qed.

(* ------------------------------------------------------------------ *)
(* Sail execution shapes                                               *)
(* ------------------------------------------------------------------ *)

Lemma execute_f2i_S_shape (rs1 : freg_id) (rd : reg_id)
    (rm_in : ST.rounding_mode) (op : ST.f_un_rm_fx_op_S) :
  Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
    ST.Regidx rd, op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        fp_sail_f2i_S_k op rmm x (fun fl r =>
          ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
            (Sail.wX_bits (ST.Regidx rd) r))
            (ST.returnM Sail.RETIRE_SUCCESS))
    end)).
Proof.
  unfold Sail.execute, Sail.execute_F_UN_RM_FX_TYPE_S, fp_sail_f2i_S_k.
  destruct op; cbn [xlen Z.geb]; reflexivity.
Qed.

Lemma execute_f2i_D_shape (rs1 : freg_id) (rd : reg_id)
    (rm_in : ST.rounding_mode) (op : ST.f_un_rm_fx_op_D) :
  Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
    ST.Regidx rd, op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        fp_sail_f2i_D_k op rmm x (fun fl r =>
          ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
            (Sail.wX_bits (ST.Regidx rd) r))
            (ST.returnM Sail.RETIRE_SUCCESS))
    end)).
Proof.
  unfold Sail.execute, Sail.execute_F_UN_RM_FX_TYPE_D, fp_sail_f2i_D_k.
  destruct op; cbn [xlen Z.geb]; reflexivity.
Qed.

Lemma execute_xf_S_shape (rs1 : reg_id) (rd : freg_id)
    (rm_in : ST.rounding_mode) (op : ST.f_un_rm_xf_op_S) :
  Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun v =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_i2f_S op rmm v in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_S (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof.
  unfold Sail.execute, Sail.execute_F_UN_RM_XF_TYPE_S, fp_sail_i2f_S.
  destruct op; cbn; reflexivity.
Qed.

Lemma execute_xf_D_shape (rs1 : reg_id) (rd : freg_id)
    (rm_in : ST.rounding_mode) (op : ST.f_un_rm_xf_op_D) :
  Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun v =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_i2f_D op rmm v in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_D (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof.
  unfold Sail.execute, Sail.execute_F_UN_RM_XF_TYPE_D, fp_sail_i2f_D.
  destruct op; cbn; reflexivity.
Qed.

Lemma execute_sd_shape (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FCVT_S_D)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_SD rmm x in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_S (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof. unfold Sail.execute, Sail.execute_F_UN_RM_FF_TYPE_D. reflexivity. Qed.

Lemma execute_ds_shape (rs1 rd : freg_id) (rm_in : ST.rounding_mode) :
  Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, ST.FCVT_D_S)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_DS rmm x in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_D (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end)).
Proof. unfold Sail.execute, Sail.execute_F_UN_RM_FF_TYPE_D. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* VM evaluation lemmas                                                *)
(* ------------------------------------------------------------------ *)

Lemma fp_eval_f2i_S_shape h s rd rs1 fmt rm_raw rm_vm
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_to_int_instr SailFloatOps h
    (I_FCvtFToI Fp32 fmt rm_raw rd rs1) =
  Some (vm_f2i_S fmt rm_vm (unbox_f32 (sail_fread s rs1))).
Proof.
  destruct fmt.
  - cbn [vm_f2i_S eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f32_to_i32].
    destruct (Sail.riscv_f32ToI32 (rm_to_bv rm_vm)
      (unbox_f32 (sail_fread s rs1))) as [fl r].
    reflexivity.
  - cbn [vm_f2i_S eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f32_to_u32].
    destruct (Sail.riscv_f32ToUi32 (rm_to_bv rm_vm)
      (unbox_f32 (sail_fread s rs1))) as [fl r].
    reflexivity.
  - cbn [vm_f2i_S eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f32_to_i64].
    destruct (Sail.riscv_f32ToI64 (rm_to_bv rm_vm)
      (unbox_f32 (sail_fread s rs1))) as [fl r].
    reflexivity.
  - cbn [vm_f2i_S eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f32_to_u64].
    destruct (Sail.riscv_f32ToUi64 (rm_to_bv rm_vm)
      (unbox_f32 (sail_fread s rs1))) as [fl r].
    reflexivity.
Qed.

Lemma fp_eval_f2i_S_pair h s rd rs1 fmt rm_raw rm_vm fl0 v0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s)
    (Eb : vm_f2i_S fmt rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  @eval_fp_to_int_instr SailFloatOps h
    (I_FCvtFToI Fp32 fmt rm_raw rd rs1) = Some (fl0, v0).
Proof.
  rewrite (fp_eval_f2i_S_shape h s rd rs1 fmt rm_raw rm_vm Hres Hrf).
  rewrite Eb. reflexivity.
Qed.

Lemma fp_eval_f2i_D_shape h s rd rs1 fmt rm_raw rm_vm
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_to_int_instr SailFloatOps h
    (I_FCvtFToI Fp64 fmt rm_raw rd rs1) =
  Some (vm_f2i_D fmt rm_vm (sail_fread s rs1)).
Proof.
  destruct fmt.
  - cbn [vm_f2i_D eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f64_to_i32].
    destruct (Sail.riscv_f64ToI32 (rm_to_bv rm_vm)
      (sail_fread s rs1)) as [fl r].
    reflexivity.
  - cbn [vm_f2i_D eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f64_to_u32].
    destruct (Sail.riscv_f64ToUi32 (rm_to_bv rm_vm)
      (sail_fread s rs1)) as [fl r].
    reflexivity.
  - cbn [vm_f2i_D eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f64_to_i64].
    destruct (Sail.riscv_f64ToI64 (rm_to_bv rm_vm)
      (sail_fread s rs1)) as [fl r].
    reflexivity.
  - cbn [vm_f2i_D eval_fp_to_int_instr]. rewrite Hres. cbn.
    unfold read_freg; rewrite Hrf. unfold SailFloatOps.
    cbn [fp_f64_to_u64].
    destruct (Sail.riscv_f64ToUi64 (rm_to_bv rm_vm)
      (sail_fread s rs1)) as [fl r].
    reflexivity.
Qed.

Lemma fp_eval_f2i_D_pair h s rd rs1 fmt rm_raw rm_vm fl0 v0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s)
    (Eb : vm_f2i_D fmt rm_vm (sail_fread s rs1) = (fl0, v0)) :
  @eval_fp_to_int_instr SailFloatOps h
    (I_FCvtFToI Fp64 fmt rm_raw rd rs1) = Some (fl0, v0).
Proof.
  rewrite (fp_eval_f2i_D_shape h s rd rs1 fmt rm_raw rm_vm Hres Hrf).
  rewrite Eb. reflexivity.
Qed.

Lemma fp_eval_i2f_S_pair h s rd rs1 fmt rm_raw rm_vm fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hx : R_xregs h s)
    (Eb : vm_i2f_S fmt rm_vm (read_xreg h rs1) = (fl0, r0)) :
  @eval_fp_from_int_instr SailFloatOps h
    (I_FCvtIToF Fp32 fmt rm_raw rd rs1) = Some (fl0, box_f32 r0).
Proof.
  destruct fmt; cbn [vm_i2f_S] in Eb; rewrite Hx in Eb;
    cbn [eval_fp_from_int_instr]; rewrite Hres; cbn; rewrite Hx;
    unfold SailFloatOps; cbn [fp_i32_to_f32 fp_u32_to_f32
      fp_i64_to_f32 fp_u64_to_f32];
    rewrite Eb; reflexivity.
Qed.

Lemma fp_eval_i2f_D_pair h s rd rs1 fmt rm_raw rm_vm fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hx : R_xregs h s)
    (Eb : vm_i2f_D fmt rm_vm (read_xreg h rs1) = (fl0, r0)) :
  @eval_fp_from_int_instr SailFloatOps h
    (I_FCvtIToF Fp64 fmt rm_raw rd rs1) = Some (fl0, r0).
Proof.
  destruct fmt; cbn [vm_i2f_D] in Eb; rewrite Hx in Eb;
    cbn [eval_fp_from_int_instr]; rewrite Hres; cbn; rewrite Hx;
    unfold SailFloatOps; cbn [fp_i32_to_f64 fp_u32_to_f64
      fp_i64_to_f64 fp_u64_to_f64];
    rewrite Eb; reflexivity.
Qed.

Lemma fp_eval_sd_pair h s rd rs1 rm_raw rm_vm fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s)
    (Eb : vm_SD rm_vm (sail_fread s rs1) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FCvtFF Fp32 rm_raw rd rs1) = Some (fl0, box_f32 r0).
Proof.
  cbn [eval_fp_arith_instr]; rewrite Hres; cbn.
  unfold read_freg; rewrite Hrf.
  unfold vm_SD in Eb. unfold SailFloatOps; cbn [fp_f64_to_f32].
  rewrite Eb; reflexivity.
Qed.

Lemma fp_eval_ds_pair h s rd rs1 rm_raw rm_vm fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrf : R_fregs h s)
    (Eb : vm_DS rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FCvtFF Fp64 rm_raw rd rs1) = Some (fl0, r0).
Proof.
  cbn [eval_fp_arith_instr]; rewrite Hres; cbn.
  unfold read_freg; rewrite Hrf.
  unfold vm_DS in Eb. unfold SailFloatOps; cbn [fp_f32_to_f64].
  rewrite Eb; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Float -> integer theorems                                           *)
(* ------------------------------------------------------------------ *)

Theorem execute_F_UN_RM_FX_TYPE_S_agrees
  fallback h s rd rs1 fmt rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_S fmt rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, vm_f2i_op_S fmt)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp32 fmt rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0)
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  destruct (sail_wX_bits_runs fallback (fp_accrue_fflags s fl0) rd v0) as [tw Hw].
  eexists.
  split.
  - rewrite execute_f2i_S_shape, rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite fp_sail_f2i_S_k_eq.
    rewrite (fp_sail_f2i_S_eq fmt rm_vm rm_sail
      (unbox_f32 (sail_fread s rs1)) Hrmbits).
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_f2i_S_pair h s rd rs1 fmt rm_raw rm_vm fl0 v0
        Hres Hrf Eb).
    + split.
      * apply R_xregs_write. apply R_xregs_accrue. exact Hx.
      * split.
        -- apply R_fregs_xwrite_accrue. exact Hrf.
        -- apply R_fcsr_xwrite_accrue. exact Hfcsr.
Qed.

Theorem execute_F_UN_RM_FX_TYPE_D_agrees
  fallback h s rd rs1 fmt rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_D fmt rm_vm (sail_fread s rs1) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, vm_f2i_op_D fmt)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp64 fmt rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  destruct (sail_wX_bits_runs fallback (fp_accrue_fflags s fl0) rd v0) as [tw Hw].
  eexists.
  split.
  - rewrite execute_f2i_D_shape, rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite fp_sail_f2i_D_k_eq.
    rewrite (fp_sail_f2i_D_eq fmt rm_vm rm_sail
      (sail_fread s rs1) Hrmbits).
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_f2i_D_pair h s rd rs1 fmt rm_raw rm_vm fl0 v0
        Hres Hrf Eb).
    + split.
      * apply R_xregs_write. apply R_xregs_accrue. exact Hx.
      * split.
        -- apply R_fregs_xwrite_accrue. exact Hrf.
        -- apply R_fcsr_xwrite_accrue. exact Hfcsr.
Qed.

(* ------------------------------------------------------------------ *)
(* Integer -> float theorems                                           *)
(* ------------------------------------------------------------------ *)

Theorem execute_F_UN_RM_XF_TYPE_S_agrees
  fallback h s rd rs1 fmt rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_S fmt rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, vm_i2f_op_S fmt)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp32 fmt rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (sail_rX_bits_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_S_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt')
    as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_xf_S_shape.
    eapply sail_run_bind with (m := Sail.rX_bits (ST.Regidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite (fp_sail_i2f_S_eq fmt rm_vm rm_sail (sail_xread s rs1) Hrmbits).
    rewrite <- Hx.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_i2f_S_pair h s rd rs1 fmt rm_raw rm_vm fl0 r0
        Hres Hx Eb).
    + split.
      * apply R_fregs_set_csr. apply R_fregs_dirty.
        eapply R_fregs_write. apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0
          R_fcsr_accrue_bridge_holds Hfcsr).
Qed.

Theorem execute_F_UN_RM_XF_TYPE_D_agrees
  fallback h s rd rs1 fmt rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_D fmt rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, vm_i2f_op_D fmt)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp64 fmt rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (sail_rX_bits_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_D_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt')
    as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_xf_D_shape.
    eapply sail_run_bind with (m := Sail.rX_bits (ST.Regidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite (fp_sail_i2f_D_eq fmt rm_vm rm_sail (sail_xread s rs1) Hrmbits).
    rewrite <- Hx.
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_i2f_D_pair h s rd rs1 fmt rm_raw rm_vm fl0 r0
        Hres Hx Eb).
    + split.
      * apply R_fregs_set_csr. apply R_fregs_dirty.
        eapply R_fregs_write. apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0
          R_fcsr_accrue_bridge_holds Hfcsr).
Qed.

(* ------------------------------------------------------------------ *)
(* Float <-> float theorems                                            *)
(* ------------------------------------------------------------------ *)

Theorem execute_FCVT_S_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_SD rm_vm (sail_fread s rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_S_D)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FCvtFF Fp32 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd
        (box_f32 r0))).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_D_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_S_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt')
    as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_sd_shape, rF_or_X_D_shape.
    eapply sail_run_bind with (m := Sail.rF_D (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite (fp_sail_SD_eq rm_vm rm_sail (sail_fread s rs1) Hrmbits).
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_sd_pair h s rd rs1 rm_raw rm_vm fl0 r0
        Hres Hrf Eb).
    + split.
      * apply R_fregs_set_csr. apply R_fregs_dirty.
        eapply R_fregs_write. apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0
          R_fcsr_accrue_bridge_holds Hfcsr).
Qed.

Theorem execute_FCVT_D_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_DS rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FF_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_D_S)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FCvtFF Fp64 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  destruct Hsel as [tsel Hsel].
  destruct (fp_rF_S_runs fallback s rs1) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_accrue_fflags s fl0)) = false).
  { rewrite fp_priv_accrue. exact Hvirt. }
  destruct (fp_wF_D_runs fallback (fp_accrue_fflags s fl0) rd r0 Hvirt')
    as [tw Hw].
  destruct (fp_accrue_fflags_runs fallback s fl0 Hvirt) as [ta Ha].
  eexists.
  split.
  - rewrite execute_ds_shape, rF_or_X_S_shape.
    eapply sail_run_bind with (m := Sail.rF_S (ST.Fregidx rs1)); [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact Hsel |].
    cbn beta iota.
    rewrite (fp_sail_DS_eq rm_vm rm_sail (unbox_f32 (sail_fread s rs1))
      Hrmbits).
    rewrite Eb.
    cbn beta iota.
    eapply fp_sail_run_bind0.
    + eapply fp_sail_run_bind0.
      * exact Ha.
      * exact Hw.
    + cbn. constructor.
  - split.
    + apply (fp_eval_ds_pair h s rd rs1 rm_raw rm_vm fl0 r0
        Hres Hrf Eb).
    + split.
      * apply R_fregs_set_csr. apply R_fregs_dirty.
        eapply R_fregs_write. apply R_fregs_accrue. exact Hrf.
      * unfold R_fcsr.
        rewrite fp_fcsr_dirty_lookup, fp_fcsr_write_freg.
        change (R_fcsr (accrue_fflags (dirty_fs (hart_csr h)) fl0)
          (fp_accrue_fflags s fl0)).
        apply (R_fcsr_accrue_dirty (hart_csr h) s fl0
          R_fcsr_accrue_bridge_holds Hfcsr).
Qed.

(* ------------------------------------------------------------------ *)
(* Per-instruction corollaries                                         *)
(* ------------------------------------------------------------------ *)

Corollary execute_FCVT_W_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_S FmtI32 rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_W_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp32 FmtI32 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_S_agrees fallback h s rd rs1 FmtI32 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_WU_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_S FmtU32 rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_WU_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp32 FmtU32 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_S_agrees fallback h s rd rs1 FmtU32 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_L_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_S FmtI64 rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_L_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp32 FmtI64 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_S_agrees fallback h s rd rs1 FmtI64 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_LU_S_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_S FmtU64 rm_vm (unbox_f32 (sail_fread s rs1)) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_S (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_LU_S)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp32 FmtU64 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_S_agrees fallback h s rd rs1 FmtU64 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_W_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_D FmtI32 rm_vm (sail_fread s rs1) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_W_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp64 FmtI32 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_D_agrees fallback h s rd rs1 FmtI32 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_WU_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_D FmtU32 rm_vm (sail_fread s rs1) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_WU_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp64 FmtU32 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_D_agrees fallback h s rd rs1 FmtU32 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_L_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_D FmtI64 rm_vm (sail_fread s rs1) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_L_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp64 FmtI64 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_D_agrees fallback h s rd rs1 FmtI64 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_LU_D_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 v0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_f2i_D FmtU64 rm_vm (sail_fread s rs1) = (fl0, v0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_FX_TYPE_D (ST.Fregidx rs1, rm_in,
        ST.Regidx rd, ST.FCVT_LU_D)))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) tr /\
    @eval_fp_to_int_instr SailFloatOps h
      (I_FCvtFToI Fp64 FmtU64 rm_raw rd rs1) = Some (fl0, v0) /\
    R_xregs (write_xreg h rd v0) (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fregs (set_csr (write_xreg h rd v0) (accrue_fflags (hart_csr h) fl0))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0) /\
    R_fcsr (hart_csr (set_csr (write_xreg h rd v0)
      (accrue_fflags (hart_csr h) fl0)))
      (sail_xwrite (fp_accrue_fflags s fl0) rd v0).
Proof.
  apply (execute_F_UN_RM_FX_TYPE_D_agrees fallback h s rd rs1 FmtU64 rm_in
    rm_raw rm_vm rm_sail fl0 v0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_S_W_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_S FmtI32 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_S_W)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp32 FmtI32 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_S_agrees fallback h s rd rs1 FmtI32 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_S_WU_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_S FmtU32 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_S_WU)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp32 FmtU32 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_S_agrees fallback h s rd rs1 FmtU32 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_S_L_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_S FmtI64 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_S_L)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp32 FmtI64 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_S_agrees fallback h s rd rs1 FmtI64 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_S_LU_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_S FmtU64 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_S (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_S_LU)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp32 FmtU64 rm_raw rd rs1) = Some (fl0, box_f32 r0) /\
    R_fregs (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd (box_f32 r0))
      (accrue_fflags (hart_csr (write_freg h rd (box_f32 r0))) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_S_agrees fallback h s rd rs1 FmtU64 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_D_W_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_D FmtI32 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_D_W)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp64 FmtI32 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_D_agrees fallback h s rd rs1 FmtI32 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_D_WU_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_D FmtU32 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_D_WU)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp64 FmtU32 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_D_agrees fallback h s rd rs1 FmtU32 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_D_L_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_D FmtI64 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_D_L)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp64 FmtI64 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_D_agrees fallback h s rd rs1 FmtI64 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.

Corollary execute_FCVT_D_LU_agrees
  fallback h s rd rs1 rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hx : R_xregs h s) (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : vm_i2f_D FmtU64 rm_vm (read_xreg h rs1) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_UN_RM_XF_TYPE_D (ST.Regidx rs1, rm_in,
        ST.Fregidx rd, ST.FCVT_D_LU)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_from_int_instr SailFloatOps h
      (I_FCvtIToF Fp64 FmtU64 rm_raw rd rs1) = Some (fl0, r0) /\
    R_fregs (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) /\
    R_fcsr (hart_csr (set_csr (write_freg h rd r0)
      (accrue_fflags (hart_csr (write_freg h rd r0)) fl0)))
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)).
Proof.
  apply (execute_F_UN_RM_XF_TYPE_D_agrees fallback h s rd rs1 FmtU64 rm_in
    rm_raw rm_vm rm_sail fl0 r0 Hres Hrmbits Hsel Hx Hrf Hfcsr Hvirt Eb).
Qed.
