(** * Architectural state after successful RV64F/D binary arithmetic *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude PCBridge
  XRegBridge HartStateEquiv MachineRegisterEquiv ClockBridge
  TrapEquivProjection PrivEquiv_MretSret BoardMstatusSdPreservation
  FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel FloatEquiv_Op
  ScalarAccessFpSignState TryStepSuccess ScalarAccessRetiredState.

Open Scope Z_scope.

Lemma scalar_fp_accrue_lookup_other s flags q :
  ST.register_beq q fp_mstatus_reg = false ->
  ST.register_beq q fp_fcsr_reg = false ->
  ST.register_lookup q (fp_accrue_fflags s flags) = ST.register_lookup q s.
Proof.
  intros Hms Hf. unfold fp_accrue_fflags; cbn beta zeta.
  destruct (@neq_vec 5 _ _); unfold fp_dirty_fd;
    now rewrite !register_lookup_set_other.
Qed.

Local Lemma scalar_fp_flag_change (old new : bv 5) :
  @neq_vec 5 old new = bool_decide (new <> old).
Proof.
  unfold neq_vec.
  apply Bool.eq_true_iff_eq.
  rewrite Bool.negb_true_iff, eq_vec_false_iff, bool_decide_eq_true.
  split; congruence.
Qed.

Local Lemma scalar_fp_accrue_mstatus cs s flags :
  R_fcsr cs s ->
  R_machine_csrs cs s ->
  ST.register_lookup fp_mstatus_reg (fp_accrue_fflags s flags) =
  csr_mstatus (accrue_fflags cs flags).
Proof.
  intros Hf Hmc.
  pose proof (R_mc_mstatus _ _ Hmc) as Hms.
  change (ST.register_lookup fp_mstatus_reg s = csr_mstatus cs) in Hms.
  change (ST.register_lookup fp_fcsr_reg s = csr_fcsr cs) in Hf.
  unfold fp_accrue_fflags, accrue_fflags; cbn beta zeta.
  rewrite Hf, fp_get_fflags_eq, scalar_fp_flag_change.
  change (@or_vec 5 (bv_extract 0 5 (csr_fcsr cs)) flags)
    with (bv_or (bv_extract 0 5 (csr_fcsr cs)) flags).
  destruct (bool_decide (bv_or (bv_extract 0 5 (csr_fcsr cs)) flags <>
      bv_extract 0 5 (csr_fcsr cs))) eqn:Hchange.
  - apply bool_decide_eq_true in Hchange.
    rewrite bool_decide_true by exact Hchange.
    rewrite scalar_fp_dirty_fd_lookup, register_lookup_set_other by reflexivity.
    rewrite Hms. reflexivity.
  - apply bool_decide_eq_false in Hchange.
    rewrite bool_decide_false by exact Hchange.
    rewrite register_lookup_set_other by reflexivity. exact Hms.
Qed.

Local Ltac scalar_fp_equate_accrued_projection H :=
  first [exact H |
    cbn [set_csr hart_csr]; unfold accrue_fflags; cbn beta zeta;
    destruct (bool_decide (_ <> _)); exact H].

(** Accruing the floating flags preserves the full relation, including the
    conditional FS/SD change when a new flag is set. *)
Theorem scalar_fp_accrue_hart_agrees h s flags :
  R_hart h s ->
  R_hart (set_csr h (accrue_fflags (hart_csr h) flags)) (fp_accrue_fflags s flags).
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hex Hct Hinh Hf Hfc Hpmp Hw Hb].
  assert (Hframe : forall q,
      ST.register_beq q fp_mstatus_reg = false ->
      ST.register_beq q fp_fcsr_reg = false ->
      ST.register_lookup q (fp_accrue_fflags s flags) = ST.register_lookup q s)
    by (intros; now apply scalar_fp_accrue_lookup_other).
  pose proof (scalar_fp_accrue_mstatus _ _ flags Hfc Hmc) as Hms.
  constructor.
  - unfold R_pc, sail_pc in *. rewrite Hframe by reflexivity. exact Hpc.
  - intro r. change (read_xreg h r = sail_xread (fp_accrue_fflags s flags) r).
    rewrite (Hx r). unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxreg; [|reflexivity].
    symmetry. apply (Hframe (ST.R_bitvector_64 x)); [|reflexivity].
    cbn [fp_mstatus_reg ST.register_beq ST.register_bitvector_64_beq].
    apply Z.eqb_neq. pose proof (sail_xreg_ordinal_range r x Hxreg).
    cbn [ST.num_of_register_bitvector_64]; lia.
  - unfold R_privilege in *. rewrite Hframe by reflexivity. exact Hpriv.
  - destruct Hmc. constructor; try exact Hms;
      rewrite Hframe by reflexivity;
      match goal with H : _ = _ |- _ => solve [scalar_fp_equate_accrued_projection H] end.
  - destruct Hsc. constructor; rewrite Hframe by reflexivity;
      match goal with H : _ = _ |- _ => solve [scalar_fp_equate_accrued_projection H] end.
  - destruct Hex. constructor; rewrite Hframe by reflexivity;
      match goal with H : _ = _ |- _ => solve [scalar_fp_equate_accrued_projection H] end.
  - destruct Hct as [Hcy Hir]. split; rewrite Hframe by reflexivity.
    + scalar_fp_equate_accrued_projection Hcy.
    + scalar_fp_equate_accrued_projection Hir.
  - unfold R_counter_inhibit in *. rewrite Hframe by reflexivity.
    scalar_fp_equate_accrued_projection Hinh.
  - apply R_fregs_set_csr. now apply R_fregs_accrue.
  - now apply R_fcsr_accrue_bridge_holds.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by reflexivity.
      scalar_fp_equate_accrued_projection (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by reflexivity.
      scalar_fp_equate_accrued_projection (Haddr i).
  - unfold R_wait, sail_hart_state in *. rewrite Hframe by reflexivity. exact Hw.
  - destruct Hb. constructor; try assumption; rewrite Hframe by reflexivity; assumption.
Qed.

Local Lemma scalar_fp_dirty_mstatus_idempotent ms :
  let dirty := mstatus_sync_sd (bv_set_field ms 13 (Z_to_bv 2 3)) in
  mstatus_sync_sd (bv_set_field dirty 13 (Z_to_bv 2 3)) = dirty.
Proof.
  intro dirty.
  assert (Hbits : bv_extract 13 2 dirty = Z_to_bv 2 3).
  { unfold dirty, mstatus_sync_sd; cbn zeta.
    rewrite bv_extract_13_2_set_bit by (unfold mstatus_SD_bit; lia).
    rewrite <- update_slice_eq_bv_set_field, extract_update_slice_same by lia.
    reflexivity. }
  assert (Hset : bv_set_field dirty 13 (Z_to_bv 2 3) = dirty).
  { rewrite <- Hbits.
    apply bv64_eq_by_testbit; intros i Hi.
    rewrite bv_bit_bv_set_field by lia.
    destruct (N.leb_spec 13 i) as [Hlo|Hlo]; destruct (N.ltb_spec i (13 + 2)) as [Hhi|Hhi];
      cbn; try reflexivity.
    rewrite !bv_bit_via_extract.
    now rewrite (bv_extract_1_in_range dirty 13 2 i Hlo Hhi). }
  rewrite Hset. unfold dirty. apply mstatus_sync_sd_idempotent.
Qed.

Local Lemma scalar_fp_dirty_accrue_commute cs flags :
  dirty_fs (accrue_fflags cs flags) = accrue_fflags (dirty_fs cs) flags.
Proof.
  unfold accrue_fflags; cbn beta zeta. rewrite csr_fcsr_dirty_fs0.
  destruct (bool_decide (bv_or (bv_extract 0 5 (csr_fcsr cs)) flags <>
      bv_extract 0 5 (csr_fcsr cs)));
    destruct cs; unfold dirty_fs; cbn beta iota zeta;
    try rewrite !scalar_fp_dirty_mstatus_idempotent; reflexivity.
Qed.

Definition scalar_fp_binary_source_body (h : HartState) rd value flags : HartState :=
  let written := write_freg h rd value in
  set_csr written (accrue_fflags (hart_csr written) flags).

Definition scalar_fp_binary_sail_body s rd value flags : ST.regstate :=
  fp_dirty_fd (fp_write_freg (fp_accrue_fflags s flags) rd value).

Theorem scalar_fp_binary_writeback_hart_agrees h s rd value flags :
  R_hart h s ->
  R_hart (scalar_fp_binary_source_body h rd value flags) (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intro Hrel.
  pose proof (scalar_fp_accrue_hart_agrees h s flags Hrel) as Haccrue.
  pose proof (scalar_fp_write_freg_hart_agrees _ _ rd value Haccrue) as Hwrite.
  assert (Horder :
    write_freg (set_csr h (accrue_fflags (hart_csr h) flags)) rd value =
    scalar_fp_binary_source_body h rd value flags).
  { unfold scalar_fp_binary_source_body, write_freg, set_csr.
    cbn [hart_csr hart_priv hart_pc hart_xregs hart_fregs hart_reservation hart_wait
      hart_sbuf hart_tlb hart_icache].
    now rewrite scalar_fp_dirty_accrue_commute. }
  rewrite Horder in Hwrite. exact Hwrite.
Qed.

Definition scalar_fp_sail_rm (rm : RoundingMode) : ST.rounding_mode :=
  match rm with
  | RM_RNE => ST.RM_RNE
  | RM_RTZ => ST.RM_RTZ
  | RM_RDN => ST.RM_RDN
  | RM_RUP => ST.RM_RUP
  | RM_RMM => ST.RM_RMM
  end.

Lemma scalar_fp_sail_rm_bits rm :
  Sail.encdec_rounding_mode_forwards (scalar_fp_sail_rm rm) = rm_to_bv rm.
Proof. destruct rm; apply bv_eq; reflexivity. Qed.

Local Lemma scalar_fp_rm_from_bits bits rm :
  rm_of_bv bits = Some rm -> bits = rm_to_bv rm.
Proof.
  intro Hrm.
  pose proof (bv_unsigned_in_range 3 bits) as Hb.
  change (0 <= bv_unsigned bits < 8) in Hb.
  assert (Hcode : bv_unsigned bits = 0 \/ bv_unsigned bits = 1 \/
    bv_unsigned bits = 2 \/ bv_unsigned bits = 3 \/ bv_unsigned bits = 4 \/
    bv_unsigned bits = 5 \/ bv_unsigned bits = 6 \/ bv_unsigned bits = 7) by lia.
  unfold rm_of_bv in Hrm.
  destruct Hcode as [H | [H | [H | [H | [H | [H | [H | H]]]]]]];
    rewrite H in Hrm; inversion Hrm; subst; apply bv_eq; exact H.
Qed.

(** The actual selector reads fcsr for dynamic rounding and performs no
    register effect for a static mode. Reserved modes cannot satisfy the
    successful source resolution premise. *)
Lemma scalar_fp_select_rounding_agrees fallback cs s rm_in rm :
  R_fcsr cs s ->
  resolve_rm (Sail.encdec_rounding_mode_forwards rm_in) (csr_fcsr cs) = Some rm ->
  exists trace, sail_run (with_registers fallback) (Sail.select_instr_or_fcsr_rm rm_in)
    s (Some (scalar_fp_sail_rm rm)) s trace.
Proof.
  intros Hf Hrm. destruct rm_in.
  1: { change (Some RM_RNE = Some rm) in Hrm. inversion Hrm; subst; eexists; constructor. }
  1: { change (Some RM_RTZ = Some rm) in Hrm. inversion Hrm; subst; eexists; constructor. }
  1: { change (Some RM_RDN = Some rm) in Hrm. inversion Hrm; subst; eexists; constructor. }
  1: { change (Some RM_RUP = Some rm) in Hrm. inversion Hrm; subst; eexists; constructor. }
  1: { change (Some RM_RMM = Some rm) in Hrm. inversion Hrm; subst; eexists; constructor. }
  change (rm_of_bv (bv_extract 5 3 (csr_fcsr cs)) = Some rm) in Hrm.
  apply scalar_fp_rm_from_bits in Hrm.
  change (ST.register_lookup fp_fcsr_reg s = csr_fcsr cs) in Hf.
  assert (Hfrm : Sail._get_Fcsr_FRM (ST.register_lookup fp_fcsr_reg s) = rm_to_bv rm).
  { rewrite Hf. unfold Sail._get_Fcsr_FRM, subrange_vec_dec.
    rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    exact Hrm. }
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as (tf & Hread).
  unfold Sail.select_instr_or_fcsr_rm; cbn [Instances.generic_eq].
  eexists. eapply sail_run_bind; [exact Hread|].
  cbn beta zeta. rewrite Hfrm. destruct rm; constructor.
Qed.

Definition scalar_fp_binary_op_S (op : FpArithOp) : ST.f_bin_rm_op_S :=
  match op with
  | FpADD => ST.FADD_S | FpSUB => ST.FSUB_S
  | FpMUL => ST.FMUL_S | FpDIV => ST.FDIV_S
  end.

Definition scalar_fp_binary_op_D (op : FpArithOp) : ST.f_bin_rm_op_D :=
  match op with
  | FpADD => ST.FADD_D | FpSUB => ST.FSUB_D
  | FpMUL => ST.FMUL_D | FpDIV => ST.FDIV_D
  end.

Definition scalar_fp_binary_sail_instr fmt op rm_in (rd rs1 rs2 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_BIN_RM_TYPE_S (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
      ST.Fregidx rd, scalar_fp_binary_op_S op)
  | Fp64 => ST.F_BIN_RM_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, rm_in,
      ST.Fregidx rd, scalar_fp_binary_op_D op)
  end.

(** The shared Sail arithmetic kernels give the floating result and accrued
    flags for each binary instruction. Both widths have the same state frame. *)
Theorem sail_scalar_fp_binary_body_agrees fallback h s fmt op rm_in rm rd rs1 rs2 :
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  R_hart h s ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm ->
  exists flags value trace,
    @eval_fp_arith_instr SailFloatOps h (I_FArith fmt op raw_rm rd rs1 rs2) = Some (flags, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_binary_sail_instr fmt op rm_in rd rs1 rs2))
      s Sail.RETIRE_SUCCESS (scalar_fp_binary_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_binary_source_body h rd value flags)
      (scalar_fp_binary_sail_body s rd value flags).
Proof.
  intros raw_rm Hrel Hrm.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (scalar_fp_select_rounding_agrees fallback (hart_csr h) s rm_in rm Hfcsr Hrm) as Hsel.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - destruct (fp_sail_bin_S (scalar_fp_binary_op_S op) (scalar_fp_sail_rm rm)
      (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2))) as (flags & result) eqn:Heval.
    destruct (execute_F_BIN_RM_TYPE_S_agrees fallback h s rd rs1 rs2 (scalar_fp_binary_op_S op)
      rm_in raw_rm rm (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hsel Hfregs Hfcsr Hvirt Heval) as (tr & Hrun & Hsource & _).
    replace (vm_fbin_op_S (scalar_fp_binary_op_S op)) with op in Hsource by (destruct op; reflexivity).
    exists flags, (box_f32 result), tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
  - destruct (fp_sail_bin_D (scalar_fp_binary_op_D op) (scalar_fp_sail_rm rm)
      (sail_fread s rs1) (sail_fread s rs2)) as (flags & result) eqn:Heval.
    destruct (execute_F_BIN_RM_TYPE_D_agrees fallback h s rd rs1 rs2 (scalar_fp_binary_op_D op)
      rm_in raw_rm rm (scalar_fp_sail_rm rm) flags result Hrm (scalar_fp_sail_rm_bits rm)
      Hsel Hfregs Hfcsr Hvirt Heval) as (tr & Hrun & Hsource & _).
    replace (vm_fbin_op_D (scalar_fp_binary_op_D op)) with op in Hsource by (destruct op; reflexivity).
    exists flags, result, tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_binary_writeback_hart_agrees.
Qed.

Lemma scalar_fp_binary_sail_body_lookup_other s rd value flags q :
  ST.register_beq q fp_mstatus_reg = false ->
  ST.register_beq q fp_fcsr_reg = false ->
  ST.register_beq q (ST.R_bitvector_64 (sail_freg rd)) = false ->
  ST.register_lookup q (scalar_fp_binary_sail_body s rd value flags) = ST.register_lookup q s.
Proof.
  intros Hms Hfc Hfreg. unfold scalar_fp_binary_sail_body.
  rewrite scalar_fp_write_lookup_other by assumption.
  now apply scalar_fp_accrue_lookup_other.
Qed.

Lemma scalar_fp_binary_source_retires `{FloatOps} cfg irqs mtime h raw fmt op rm_raw
    rd rs1 rs2 tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  let ins := I_FArith fmt op rm_raw rd rs1 rs2 in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some ins) tlb ic) ->
  eval_fp_arith_instr fetched ins = Some (flags, value) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (scalar_fp_binary_source_body fetched rd value flags) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched ins Hwait Hnone Henabled Hfetch Heval.
  assert (Heval_old : eval_fp_arith_instr h ins = Some (flags, value)).
  { unfold ins, fetched in *. destruct fmt, op; exact Heval. }
  unfold scalar_fp_binary_source_body, fetched.
  eapply StepUsing_FP_WriteFreg with (ins := ins);
    [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | reflexivity |].
  exact (or_introl Heval_old).
Qed.

Local Ltac scalar_fp_binary_fixed_register rd :=
  first [reflexivity |
    let Hr := fresh "Hfreg" in
    pose proof (sail_freg_num_range rd) as Hr;
    cbn [ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    cbn [ST.num_of_register_bitvector_64] in *; lia].

Lemma scalar_fp_binary_postlude_agrees h s rd value flags :
  let source := scalar_fp_binary_source_body h rd value flags in
  let body := scalar_fp_binary_sail_body s rd value flags in
  R_hart h s ->
  clock_gate s (ST.register_lookup ClockBridge.sail_priv_reg s) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  R_hart (retire_to source (sail_nextpc s))
    (tick_clock_state (successful_try_step_state body)).
Proof.
  intros source body Hrel Hcy Hir.
  pose proof (scalar_fp_binary_writeback_hart_agrees h s rd value flags Hrel) as Hbody.
  assert (Hframe : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r fp_fcsr_reg = false ->
    ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Hms Hfc Hfr. unfold body. now apply scalar_fp_binary_sail_body_lookup_other. }
  assert (Hnext : sail_nextpc body = sail_nextpc s).
  { unfold sail_nextpc. rewrite Hframe by scalar_fp_binary_fixed_register rd. reflexivity. }
  assert (Hinh : csr_mcountinhibit (hart_csr source) = csr_mcountinhibit (hart_csr h)).
  { unfold source, scalar_fp_binary_source_body.
    cbn [set_csr hart_csr write_freg].
    unfold accrue_fflags; cbn beta zeta. destruct (bool_decide (_ <> _)); reflexivity. }
  rewrite <- Hnext.
  apply scalar_retire_to_hart_agrees; [exact Hbody | | |].
  - unfold clock_gate in *. rewrite !Hframe by scalar_fp_binary_fixed_register rd.
    now rewrite Hinh.
  - rewrite Hframe by scalar_fp_binary_fixed_register rd. now rewrite Hinh.
  - exact (R_hart_no_trigger_index _ _ Hbody).
Qed.
