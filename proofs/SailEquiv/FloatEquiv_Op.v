From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge HartStateEquiv
  SailPostlude Bitfield FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel.

Module ST := HartStateEquiv.ST.
Module Sail := sail_riscv.
Open Scope Z_scope.

(** This file proves the instruction bodies of the RV64F/D binary arithmetic
    family [FADD/FSUB/FMUL/FDIV].  The Sail state produced by
    [execute_F_BIN_RM_TYPE_S]/[_D] is described exactly by
    [fp_accrue_fflags], [fp_write_freg], and [fp_dirty_fd]; the main
    theorems prove the corresponding Sail runs and the destination
    floating-point register and [fcsr] relations. *)

Definition R_fcsr_accrue_bridge : Prop :=
  forall (cs : CsrState) (s : ST.regstate) (fl : mword 5),
    R_fcsr cs s ->
    R_fcsr (accrue_fflags cs fl) (fp_accrue_fflags s fl).

Lemma fp_get_fflags_eq (v : mword 32) :
  fp_get_fflags v = bv_extract 0 5 v.
Proof.
  unfold fp_get_fflags, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Lemma fp_set_fflags_eq (v : mword 32) (x : mword 5) :
  fp_set_fflags v x = bv_set_field v 0 x.
Proof.
  change (mword 5) with (bv 5) in x. change (mword 32) with (bv 32) in v.
  unfold fp_set_fflags, update_subrange_vec_dec, MachineWord.update_slice,
    MachineWord.slice, bv_set_field.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  apply bv_eq.
  rewrite !Z_to_bv_unsigned, !bv_concat_unsigned, !bv_extract_unsigned.
  change (Z.of_N 0) with 0. change (Z.of_N 5) with 5.
  change (Z.of_N (32 - 5 - 0)) with 27. change (Z.of_N (32 - 1 - 4)) with 27.
  change (Z.of_N 32) with 32.
  rewrite !Z.shiftl_0_r, !Z.shiftr_0_r.
  pose proof (bv_unsigned_in_range 32 v) as Hv.
  pose proof (bv_unsigned_in_range 5 x) as Hx.
  change (bv_modulus 32) with (2 ^ 32) in Hv.
  change (bv_modulus 5) with 32 in Hx.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.to_N MachineWord.Z_idx Z.sub Z.add].
  change (Z.ones 5) with 31.
  rewrite ?Z.shiftr_0_r, ?Z.mod_1_r, ?Z.lor_0_r.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec k 32) as [Hk32|Hk32].
  2: {
    cbn. rewrite !Z.lor_spec, !Z.shiftl_spec by lia.
    rewrite !Z.testbit_mod_pow2 by lia.
    destruct (Z.ltb_spec (k - 5) 27); [lia|].
    assert (Hxk : Z.testbit (bv_unsigned x) k = false).
    { rewrite <- (Z.mod_small (bv_unsigned x) 32 Hx). change 32 with (2 ^ 5).
      rewrite Z.testbit_mod_pow2 by lia. destruct (Z.ltb_spec k 5); [lia|reflexivity]. }
    transitivity false.
    - apply Bool.orb_false_intro; [|exact Hxk].
      apply Bool.andb_false_intro1. apply Z.ltb_ge.
      cbn [Z.of_N Z.to_N Z.sub Z.add]. lia.
    - reflexivity.
  }
  cbn.
  rewrite !Z.lor_spec, !Z.land_spec, Z.lnot_spec by lia.
  rewrite !Z.shiftl_spec by lia.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec k 5) as [Hk5|Hk5].
  - assert (Hk_sub : k - 5 < 0) by lia.
    rewrite (Z.testbit_neg_r _ (k - 5) Hk_sub).
    assert (Ht31 : Z.testbit 31 k = true).
    { change 31 with (Z.ones 5). rewrite Z.testbit_ones by lia.
      destruct (Z.ltb_spec k 5); [destruct (Z.leb_spec 0 k); [reflexivity|lia]|lia]. }
    rewrite Ht31. cbn.
    rewrite !Bool.andb_false_r, !Bool.orb_false_l.
    reflexivity.
  - assert (Ht31 : Z.testbit 31 k = false).
    { change 31 with (Z.ones 5). rewrite Z.testbit_ones by lia.
      destruct (Z.ltb_spec k 5); [lia|destruct (Z.leb_spec 0 k); [reflexivity|lia]]. }
    rewrite Ht31. cbn.
    destruct (Z.ltb_spec (k - 5) 27) as [Hk27|Hk27]; [|lia].
    rewrite Z.shiftr_spec by lia.
    replace (k - 5 + 5) with k by lia.
    assert (Hxk : Z.testbit (bv_unsigned x) k = false).
    { rewrite <- (Z.mod_small (bv_unsigned x) 32 Hx). change 32 with (2 ^ 5).
      rewrite Z.testbit_mod_pow2 by lia. destruct (Z.ltb_spec k 5); [lia|reflexivity]. }
    rewrite !Bool.andb_true_r.
    transitivity (Z.testbit (bv_unsigned v) k).
    + rewrite <- Bool.orb_false_r with (b := Z.testbit (bv_unsigned v) k).
      f_equal; [|exact Hxk].
      assert (Hlt : (k - Z.of_N (0 + Z.to_N (4 - (0 - 1))) <?
        Z.of_N (32 - Z.to_N (4 - (0 - 1)) - 0)) = true) by (apply Z.ltb_lt; cbn; lia).
      rewrite Hlt. replace (k - Z.of_N (0 + Z.to_N (4 - (0 - 1))) +
        Z.of_N (0 + Z.to_N (4 - (0 - 1)))) with k by lia. reflexivity.
    + symmetry. transitivity (Z.testbit (bv_unsigned v) k || false).
      { f_equal. exact Hxk. }
      apply Bool.orb_false_r.
  - reflexivity.
  - reflexivity.
Qed.

Lemma R_fcsr_accrue_bridge_holds : R_fcsr_accrue_bridge.
Proof.
  intros cs s fl Hcs.
  unfold R_fcsr, accrue_fflags, fp_accrue_fflags in *.
  rewrite <- Hcs.
  destruct (@neq_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s))
    (@or_vec 5 (fp_get_fflags (ST.register_lookup fp_fcsr_reg s)) fl)).
  - unfold fp_dirty_fd.
    rewrite (register_lookup_set_other fp_mstatus_reg fp_fcsr_reg) by reflexivity.
    rewrite (register_lookup_set_other fp_mstatus_reg fp_fcsr_reg) by reflexivity.
    rewrite register_lookup_set_same.
    rewrite fp_get_fflags_eq, fp_set_fflags_eq.
    destruct (bool_decide _); [unfold dirty_fs|]; cbn [csr_fcsr]; reflexivity.
  - rewrite register_lookup_set_same.
    rewrite fp_get_fflags_eq, fp_set_fflags_eq.
    destruct (bool_decide _); [unfold dirty_fs|]; cbn [csr_fcsr]; reflexivity.
Qed.

Definition vm_fbin_op_S (op : ST.f_bin_rm_op_S) : FpArithOp :=
  match op with
  | ST.FADD_S => FpADD | ST.FSUB_S => FpSUB
  | ST.FMUL_S => FpMUL | ST.FDIV_S => FpDIV
  end.

Definition fp_sail_bin_S (op : ST.f_bin_rm_op_S) (rm : ST.rounding_mode)
    (x y : mword 32) : mword 5 * mword 32 :=
  match op with
  | ST.FADD_S => Sail.riscv_f32Add (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FSUB_S => Sail.riscv_f32Sub (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FMUL_S => Sail.riscv_f32Mul (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FDIV_S => Sail.riscv_f32Div (Sail.encdec_rounding_mode_forwards rm) x y
  end.

Definition fp_sail_box_S (op : ST.f_bin_rm_op_S) (rm : ST.rounding_mode)
    (x y : mword 32) : fp_flags * word64 :=
  let '(fl, r) := fp_sail_bin_S op rm x y in (fl, box_f32 r).

Lemma fp_eval_S_eq h s rd rs1 rs2 op rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FArith Fp32 (vm_fbin_op_S op) rm_raw rd rs1 rs2) =
  Some (let '(fl, r) := fp_sail_bin_S op rm_sail
          (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))
        in (fl, box_f32 r)).
Proof.
  destruct op.
  - cbn [vm_fbin_op_S eval_fp_arith_instr fp_sail_bin_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_add].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32Add (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_S eval_fp_arith_instr fp_sail_bin_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_sub].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32Sub (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_S eval_fp_arith_instr fp_sail_bin_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_mul].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32Mul (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_S eval_fp_arith_instr fp_sail_bin_S]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f32_div].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f32Div (Sail.encdec_rounding_mode_forwards rm_sail)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as [f0 r0].
    reflexivity.
Qed.

Lemma rF_or_X_S_shape (r : freg_id) :
  Sail.rF_or_X_S (ST.Fregidx r) = Sail.rF_S (ST.Fregidx r).
Proof.
  unfold Sail.rF_or_X_S.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma wF_or_X_S_shape (r : freg_id) (v : mword 32) :
  Sail.wF_or_X_S (ST.Fregidx r) v = Sail.wF_S (ST.Fregidx r) v.
Proof.
  unfold Sail.wF_or_X_S.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm
       ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp ST.not negb
       Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma fp_rF_S_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (Sail.rF_S (ST.Fregidx r))
    s (unbox_f32 (sail_fread s r)) s tr.
Proof.
  rewrite rF_S_shape.
  destruct (fp_rF_bits_runs fallback s r) as [t1 H1].
  exists (t1 ++ [])%list.
  eapply sail_run_bind; [exact H1 |].
  cbn beta.
  change (sail_fread2 s r) with (sail_fread s r).
  rewrite sail_nan_unbox32.
  constructor.
Qed.

Lemma fp_wF_S_runs fallback s r v
    (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false) :
  exists tr, sail_run (with_registers fallback) (Sail.wF_S (ST.Fregidx r) v)
    s tt (fp_dirty_fd (fp_write_freg s r (box_f32 v))) tr.
Proof.
  rewrite wF_S_shape, sail_nan_box32.
  exact (fp_wF_bits_runs fallback s r (box_f32 v) Hvirt).
Qed.

Lemma fp_rF_D_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (Sail.rF_D (ST.Fregidx r))
    s (sail_fread s r) s tr.
Proof.
  rewrite rF_D_shape.
  destruct (fp_rF_bits_runs fallback s r) as [t1 H1].
  exists (t1 ++ [])%list.
  eapply sail_run_bind; [exact H1 |].
  cbn beta.
  change (sail_fread2 s r) with (sail_fread s r).
  rewrite autocast_refl.
  constructor.
Qed.

Lemma fp_wF_D_runs fallback s r v
    (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false) :
  exists tr, sail_run (with_registers fallback) (Sail.wF_D (ST.Fregidx r) v)
    s tt (fp_dirty_fd (fp_write_freg s r v)) tr.
Proof.
  rewrite wF_D_shape.
  change (autocast (T := mword) v) with v.
  exact (fp_wF_bits_runs fallback s r v Hvirt).
Qed.

Lemma execute_S_dispatch (rs1 rs2 rd : freg_id) (rm_in : ST.rounding_mode)
    (op : ST.f_bin_rm_op_S) :
  Sail.execute (ST.F_BIN_RM_TYPE_S (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  Sail.execute_F_BIN_RM_TYPE_S (ST.Fregidx rs2) (ST.Fregidx rs1) rm_in
    (ST.Fregidx rd) op.
Proof. reflexivity. Qed.

Lemma execute_S_shape (rs1 rs2 rd : freg_id) (rm_in : ST.rounding_mode)
    (op : ST.f_bin_rm_op_S) :
  Sail.execute (ST.F_BIN_RM_TYPE_S (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_S (ST.Fregidx rs2)) (fun y =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_bin_S op rmm x y in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_S (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end))).
Proof.
  rewrite execute_S_dispatch.
  unfold Sail.execute_F_BIN_RM_TYPE_S.
  destruct op; reflexivity.
Qed.

Lemma fp_eval_S_pair h s rd rs1 rs2 op rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_sail_bin_S op rm_sail
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FArith Fp32 (vm_fbin_op_S op) rm_raw rd rs1 rs2) =
  Some (fl0, box_f32 r0).
Proof.
  rewrite (fp_eval_S_eq h s rd rs1 rs2 op rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Theorem execute_F_BIN_RM_TYPE_S_agrees
  fallback h s rd rs1 rs2 op rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_bin_S op rm_sail
    (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_RM_TYPE_S (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd (box_f32 r0))) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FArith Fp32 (vm_fbin_op_S op) rm_raw rd rs1 rs2) = Some (fl0, box_f32 r0) /\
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
    + apply (fp_eval_S_pair h s rd rs1 rs2 op rm_raw rm_vm rm_sail fl0 r0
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

Definition vm_fbin_op_D (op : ST.f_bin_rm_op_D) : FpArithOp :=
  match op with
  | ST.FADD_D => FpADD | ST.FSUB_D => FpSUB
  | ST.FMUL_D => FpMUL | ST.FDIV_D => FpDIV
  end.

Definition fp_sail_bin_D (op : ST.f_bin_rm_op_D) (rm : ST.rounding_mode)
    (x y : mword 64) : mword 5 * mword 64 :=
  match op with
  | ST.FADD_D => Sail.riscv_f64Add (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FSUB_D => Sail.riscv_f64Sub (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FMUL_D => Sail.riscv_f64Mul (Sail.encdec_rounding_mode_forwards rm) x y
  | ST.FDIV_D => Sail.riscv_f64Div (Sail.encdec_rounding_mode_forwards rm) x y
  end.

Lemma fp_eval_D_eq h s rd rs1 rs2 op rm_raw rm_vm rm_sail
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FArith Fp64 (vm_fbin_op_D op) rm_raw rd rs1 rs2) =
  Some (let '(fl, r) := fp_sail_bin_D op rm_sail
          (sail_fread s rs1) (sail_fread s rs2)
        in (fl, r)).
Proof.
  destruct op.
  - cbn [vm_fbin_op_D eval_fp_arith_instr fp_sail_bin_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_add].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64Add (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2)) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_D eval_fp_arith_instr fp_sail_bin_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_sub].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64Sub (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2)) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_D eval_fp_arith_instr fp_sail_bin_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_mul].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64Mul (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2)) as [f0 r0].
    reflexivity.
  - cbn [vm_fbin_op_D eval_fp_arith_instr fp_sail_bin_D]; rewrite Hres; cbn.
    unfold SailFloatOps; cbn [fp_f64_div].
    rewrite <- Hrmbits, !Hrf.
    destruct (Sail.riscv_f64Div (Sail.encdec_rounding_mode_forwards rm_sail)
      (sail_fread s rs1) (sail_fread s rs2)) as [f0 r0].
    reflexivity.
Qed.

Lemma fp_eval_D_pair h s rd rs1 rs2 op rm_raw rm_vm rm_sail fl0 r0
    (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
    (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
    (Hrf : R_fregs h s)
    (Eb : fp_sail_bin_D op rm_sail (sail_fread s rs1) (sail_fread s rs2) = (fl0, r0)) :
  @eval_fp_arith_instr SailFloatOps h
    (I_FArith Fp64 (vm_fbin_op_D op) rm_raw rd rs1 rs2) = Some (fl0, r0).
Proof.
  rewrite (fp_eval_D_eq h s rd rs1 rs2 op rm_raw rm_vm rm_sail
    Hres Hrmbits Hrf).
  rewrite Eb. reflexivity.
Qed.

Lemma execute_D_dispatch (rs1 rs2 rd : freg_id) (rm_in : ST.rounding_mode)
    (op : ST.f_bin_rm_op_D) :
  Sail.execute (ST.F_BIN_RM_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  Sail.execute_F_BIN_RM_TYPE_D (ST.Fregidx rs2) (ST.Fregidx rs1) rm_in
    (ST.Fregidx rd) op.
Proof. reflexivity. Qed.

Lemma execute_D_shape (rs1 rs2 rd : freg_id) (rm_in : ST.rounding_mode)
    (op : ST.f_bin_rm_op_D) :
  Sail.execute (ST.F_BIN_RM_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
    ST.Fregidx rd, op)) =
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs1)) (fun x =>
  ST.Defs.bind (Sail.rF_or_X_D (ST.Fregidx rs2)) (fun y =>
  ST.Defs.bind (Sail.select_instr_or_fcsr_rm rm_in) (fun o =>
    match o with
    | None => ST.returnM (ST.Illegal_Instruction tt)
    | Some rmm =>
        let '(fl, r) := fp_sail_bin_D op rmm x y in
        ST.Defs.bind0 (ST.Defs.bind0 (Sail.accrue_fflags fl)
          (Sail.wF_or_X_D (ST.Fregidx rd) r))
          (ST.returnM Sail.RETIRE_SUCCESS)
    end))).
Proof.
  rewrite execute_D_dispatch.
  unfold Sail.execute_F_BIN_RM_TYPE_D.
  destruct op; reflexivity.
Qed.

Lemma rF_or_X_D_shape (r : freg_id) :
  Sail.rF_or_X_D (ST.Fregidx r) = Sail.rF_D (ST.Fregidx r).
Proof.
  unfold Sail.rF_or_X_D.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.or_boolM ST.Defs.and_boolM
       ST.Defs.returnm ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp
       ST.not negb Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Lemma wF_or_X_D_shape (r : freg_id) (v : mword 64) :
  Sail.wF_or_X_D (ST.Fregidx r) v = Sail.wF_D (ST.Fregidx r) v.
Proof.
  unfold Sail.wF_or_X_D.
  rewrite hsF, hsZ.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.or_boolM ST.Defs.and_boolM
       ST.Defs.returnm ST.returnM ST.Defs.assert_exp' ST.Defs.assert_exp
       ST.not negb Sail.flen Z.geb Z.mul].
  reflexivity.
Qed.

Theorem execute_F_BIN_RM_TYPE_D_agrees
  fallback h s rd rs1 rs2 op rm_in rm_raw rm_vm rm_sail fl0 r0
  (Hres : resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm_vm)
  (Hrmbits : Sail.encdec_rounding_mode_forwards rm_sail = rm_to_bv rm_vm)
  (Hsel : exists tr, sail_run (with_registers fallback)
    (Sail.select_instr_or_fcsr_rm rm_in) s (Some rm_sail) s tr)
  (Hrf : R_fregs h s)
  (Hfcsr : R_fcsr (hart_csr h) s)
  (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false)
  (Eb : fp_sail_bin_D op rm_sail (sail_fread s rs1) (sail_fread s rs2) = (fl0, r0)) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.F_BIN_RM_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
        ST.Fregidx rd, op)))
      s Sail.RETIRE_SUCCESS
      (fp_dirty_fd (fp_write_freg (fp_accrue_fflags s fl0) rd r0)) tr /\
    @eval_fp_arith_instr SailFloatOps h
      (I_FArith Fp64 (vm_fbin_op_D op) rm_raw rd rs1 rs2) = Some (fl0, r0) /\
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
    + apply (fp_eval_D_pair h s rd rs1 rs2 op rm_raw rm_vm rm_sail fl0 r0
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
