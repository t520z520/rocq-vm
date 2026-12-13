(** * Full architectural comparison and integer writeback for RV64F/D *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  MachineRegisterEquiv XRegBridge PCBridge ClockBridge TryStepSuccess CsrEquiv_PlainRw
  FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_CmpClass ScalarAccessFpBinaryState
  ScalarAccessLoadState ScalarAccessRetiredState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_fp_compare_sail_instr fmt op (rd : reg_id) (rs1 rs2 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_BIN_TYPE_X_S (ST.Fregidx rs2, ST.Fregidx rs1, ST.Regidx rd, fp_cmp_op_S op)
  | Fp64 => ST.F_BIN_X_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, ST.Regidx rd, fp_cmp_op_D op)
  end.

Definition scalar_fp_compare_source_body (h : HartState) rd value flags : HartState :=
  set_csr (write_xreg h rd value) (accrue_fflags (hart_csr h) flags).

Definition scalar_fp_compare_sail_body s rd value flags : ST.regstate :=
  sail_xwrite (fp_accrue_fflags s flags) rd value.

Lemma scalar_fp_compare_writeback_hart_agrees h s rd value flags :
  R_hart h s ->
  R_hart (scalar_fp_compare_source_body h rd value flags)
    (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intro Hrel. unfold scalar_fp_compare_source_body, scalar_fp_compare_sail_body.
  replace (set_csr (write_xreg h rd value) (accrue_fflags (hart_csr h) flags)) with
    (write_xreg (set_csr h (accrue_fflags (hart_csr h) flags)) rd value).
  - apply R_hart_write_xreg. now apply scalar_fp_accrue_hart_agrees.
  - unfold write_xreg, set_csr. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem sail_scalar_fp_compare_body_agrees fallback h s fmt op rd rs1 rs2 :
  R_hart h s ->
  exists flags value trace,
    @eval_fp_to_int_instr SailFloatOps h (I_FCmp fmt op rd rs1 rs2) = Some (flags, value) /\
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_compare_sail_instr fmt op rd rs1 rs2))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value flags) trace /\
    R_hart (scalar_fp_compare_source_body h rd value flags)
      (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intros Hrel.
  pose proof (R_hart_xregs _ _ Hrel) as Hx.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - destruct (fp_sail_cmp_S op (unbox_f32 (sail_fread s rs1)) (unbox_f32 (sail_fread s rs2)))
      as (flags & result) eqn:Heval.
    destruct (execute_FCmp_S_agrees fallback h s rd rs1 rs2 op flags result
      Hx Hfregs Hfcsr Hvirt Heval) as (tr & Hrun & Hsource & _).
    exists flags, (bool_to_bv 64 result), tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_compare_writeback_hart_agrees.
  - destruct (fp_sail_cmp_D op (sail_fread s rs1) (sail_fread s rs2))
      as (flags & result) eqn:Heval.
    destruct (execute_FCmp_D_agrees fallback h s rd rs1 rs2 op flags result
      Hx Hfregs Hfcsr Hvirt Heval) as (tr & Hrun & Hsource & _).
    exists flags, (bool_to_bv 64 result), tr. split; [exact Hsource|]. split; [exact Hrun|].
    now apply scalar_fp_compare_writeback_hart_agrees.
Qed.

Lemma scalar_fp_compare_sail_body_lookup_other s rd value flags q :
  ST.register_beq q fp_mstatus_reg = false ->
  ST.register_beq q fp_fcsr_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (scalar_fp_compare_sail_body s rd value flags) = ST.register_lookup q s.
Proof.
  intros Hms Hfc Hxreg. unfold scalar_fp_compare_sail_body.
  rewrite sail_xwrite_lookup_other by exact Hxreg.
  now apply scalar_fp_accrue_lookup_other.
Qed.

Ltac scalar_fp_compare_fixed_register rd :=
  first [reflexivity |
    let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [reflexivity |
      apply register_bitvector_64_beq_false;
      let Hr := fresh "Hreg" in
      pose proof (sail_xreg_ordinal_range rd x Hx) as Hr;
      cbn [ST.num_of_register_bitvector_64]; lia]].

Lemma scalar_fp_compare_postlude_agrees h s rd value flags :
  let source := scalar_fp_compare_source_body h rd value flags in
  let body := scalar_fp_compare_sail_body s rd value flags in
  R_hart h s ->
  clock_gate s (ST.register_lookup ClockBridge.sail_priv_reg s) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  R_hart (retire_to source (sail_nextpc s))
    (tick_clock_state (successful_try_step_state body)).
Proof.
  intros source body Hrel Hcy Hir.
  pose proof (scalar_fp_compare_writeback_hart_agrees h s rd value flags Hrel) as Hbody.
  assert (Hframe : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r fp_fcsr_reg = false ->
    (forall x, sail_xreg rd = Some x -> ST.register_beq r (ST.R_bitvector_64 x) = false) ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Hms Hfc Hxreg. unfold body. now apply scalar_fp_compare_sail_body_lookup_other. }
  assert (Hnext : sail_nextpc body = sail_nextpc s).
  { unfold sail_nextpc. rewrite Hframe by scalar_fp_compare_fixed_register rd. reflexivity. }
  assert (Hinh : csr_mcountinhibit (hart_csr source) = csr_mcountinhibit (hart_csr h)).
  { unfold source, scalar_fp_compare_source_body. cbn [set_csr hart_csr].
    unfold accrue_fflags; cbn beta zeta. destruct (bool_decide (_ <> _)); reflexivity. }
  rewrite <- Hnext.
  apply scalar_retire_to_hart_agrees; [exact Hbody | | |].
  - unfold clock_gate in *. rewrite !Hframe by scalar_fp_compare_fixed_register rd.
    now rewrite Hinh.
  - rewrite Hframe by scalar_fp_compare_fixed_register rd. now rewrite Hinh.
  - exact (R_hart_no_trigger_index _ _ Hbody).
Qed.

Lemma scalar_fp_compare_source_retires `{FloatOps} cfg irqs mtime h raw fmt op
    rd rs1 rs2 tlb ic txns flags value :
  let fetched := set_icache (set_tlb h tlb) ic in
  let ins := I_FCmp fmt op rd rs1 rs2 in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some ins) tlb ic) ->
  eval_fp_to_int_instr fetched ins = Some (flags, value) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (scalar_fp_compare_source_body fetched rd value flags) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched ins Hwait Hnone Henabled Hfetch Heval.
  assert (Heval_old : eval_fp_to_int_instr h ins = Some (flags, value)).
  { unfold ins, fetched in *. destruct fmt, op; exact Heval. }
  unfold scalar_fp_compare_source_body, fetched.
  eapply StepUsing_FP_WriteXreg with (ins := ins);
    [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | reflexivity | exact Heval_old].
Qed.
