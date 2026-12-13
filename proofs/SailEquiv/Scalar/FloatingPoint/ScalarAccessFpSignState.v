(** * Architectural state after an ordinary FSGNJ.S or FSGNJ.D body *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge XRegBridge
  HartStateEquiv MachineRegisterEquiv ClockBridge SailPostlude
  PrivEquiv_MretSret TrapEquivProjection FloatEquiv_Freg FloatEquiv_Dirty FloatEquiv_Rel
  FloatEquiv_Op FloatEquiv_Sgnj FloatEquiv_CmpClass
  TryStepSuccess ScalarAccessRetiredState.

Open Scope Z_scope.

Lemma scalar_fp_accrue_none cs : accrue_fflags cs fflag_NONE = cs.
Proof.
  unfold accrue_fflags, fflag_NONE.
  set (old := bv_extract 0 5 (csr_fcsr cs)).
  assert (Hflags : bv_or old (Z_to_bv 5 0) = old) by (apply bv_or_0_r; reflexivity).
  rewrite Hflags. unfold old.
  rewrite bv_set_field_zero_extract32, bool_decide_false by congruence.
  destruct cs; reflexivity.
Qed.

Lemma scalar_fp_dirty_fd_lookup s :
  ST.register_lookup fp_mstatus_reg (fp_dirty_fd s) =
  mstatus_sync_sd (bv_set_field (ST.register_lookup fp_mstatus_reg s) 13 (Z_to_bv 2 3)).
Proof.
  unfold fp_dirty_fd.
  rewrite register_lookup_set_same.
  assert (Hfs : forall ms : word64,
    @update_subrange_vec_dec 64 ms 14 13 (Sail.extStatus_map_forwards ST.Dirty) =
    bv_set_field ms 13 (Z_to_bv 2 3)).
  { intros ms. unfold update_subrange_vec_dec. rewrite autocast_refl.
    unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    apply update_slice_eq_bv_set_field. lia. }
  assert (Hsd : forall ms : word64,
    @update_subrange_vec_dec 64 ms 63 63 ('b"1") = bv_set_bit ms 63 true).
  { intros ms. unfold update_subrange_vec_dec. rewrite autocast_refl.
    unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    apply (update_slice_1_eq_bv_set_bit ms 63 ('b"1")). lia. }
  rewrite Hfs, Hsd. unfold mstatus_sync_sd.
  assert (Hextract : forall ms : word64,
    bv_extract 13 2 (bv_set_field ms 13 (Z_to_bv 2 3)) = Z_to_bv 2 3).
  { intros ms. rewrite <- update_slice_eq_bv_set_field by lia.
    now rewrite extract_update_slice_same by lia. }
  rewrite bool_decide_true; [reflexivity |].
  change (bv_unsigned (bv_extract 13 2
    (bv_set_field (ST.register_lookup fp_mstatus_reg s) 13 (Z_to_bv 2 3))) = 3).
  now rewrite Hextract.
Qed.

Lemma scalar_fp_write_lookup_other s rd value r :
  ST.register_beq r fp_mstatus_reg = false ->
  ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
  ST.register_lookup r (fp_dirty_fd (fp_write_freg s rd value)) =
    ST.register_lookup r s.
Proof.
  intros Hstatus Hfreg. unfold fp_dirty_fd, fp_write_freg.
  now rewrite !register_lookup_set_other.
Qed.

Local Ltac scalar_fp_fixed_register rd :=
  first [reflexivity |
    let Hr := fresh "Hfreg" in
    pose proof (sail_freg_num_range rd) as Hr;
    cbn [ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    cbn [ST.num_of_register_bitvector_64] in *; lia].

(** A generated floating register write sets FS to Dirty and SD to one. *)
Theorem scalar_fp_write_freg_hart_agrees h s rd value :
  R_hart h s -> R_hart (write_freg h rd value) (fp_dirty_fd (fp_write_freg s rd value)).
Proof.
  intros [Hpc Hx Hp Hmc Hsc Hextra Hct Hin Hf Hfc Hpmp Hw Hb].
  assert (Hlookup : forall r,
      ST.register_beq r fp_mstatus_reg = false ->
      ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
      ST.register_lookup r (fp_dirty_fd (fp_write_freg s rd value)) = ST.register_lookup r s)
    by (intros; now apply scalar_fp_write_lookup_other).
  constructor.
  - unfold R_pc, sail_pc in *. rewrite Hlookup by scalar_fp_fixed_register rd.
    exact Hpc.
  - intro r. unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hxreg.
    + rewrite Hlookup.
      * specialize (Hx r). unfold sail_xread in Hx. now rewrite Hxreg in Hx.
      * cbn [fp_mstatus_reg ST.register_beq ST.register_bitvector_64_beq].
        apply Z.eqb_neq. pose proof (sail_xreg_ordinal_range r x Hxreg).
        cbn [ST.num_of_register_bitvector_64]; lia.
      * cbn [ST.register_beq ST.register_bitvector_64_beq].
        apply Z.eqb_neq. pose proof (sail_xreg_ordinal_range r x Hxreg).
        pose proof (sail_freg_num_range rd). lia.
    + specialize (Hx r). unfold sail_xread in Hx. now rewrite Hxreg in Hx.
  - unfold R_privilege in *. rewrite Hlookup by scalar_fp_fixed_register rd. exact Hp.
  - destruct Hmc as [Hmisa Hstatus Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hlookup by scalar_fp_fixed_register rd; assumption).
    change (ST.register_lookup fp_mstatus_reg (fp_dirty_fd (fp_write_freg s rd value)) =
      csr_mstatus (dirty_fs (hart_csr h))).
    rewrite scalar_fp_dirty_fd_lookup.
    unfold fp_write_freg.
    rewrite register_lookup_set_other by scalar_fp_fixed_register rd.
    unfold fp_mstatus_reg. now rewrite Hstatus.
  - destruct Hsc. constructor; rewrite Hlookup by scalar_fp_fixed_register rd; assumption.
  - destruct Hextra. constructor; rewrite Hlookup by scalar_fp_fixed_register rd; assumption.
  - destruct Hct as [Hcy Hir]. split; rewrite Hlookup by scalar_fp_fixed_register rd; assumption.
  - unfold R_counter_inhibit in *. rewrite Hlookup by scalar_fp_fixed_register rd. exact Hin.
  - now apply R_fregs_dirty, R_fregs_write.
  - now apply R_fcsr_write_freg_only.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at. rewrite Hlookup by scalar_fp_fixed_register rd. apply Hcfg.
    + unfold sail_pmpaddr_at. rewrite Hlookup by scalar_fp_fixed_register rd. apply Haddr.
  - unfold R_wait, sail_hart_state in *. rewrite Hlookup by scalar_fp_fixed_register rd. exact Hw.
  - destruct Hb. constructor; try assumption;
      rewrite Hlookup by scalar_fp_fixed_register rd; assumption.
Qed.

Definition scalar_fp_sign_value (fmt : FpWidth) (op : FpSgnjOp) (x y : word64) : word64 :=
  match fmt with
  | Fp32 => box_f32 (eval_fsgnj32 op (unbox_f32 x) (unbox_f32 y))
  | Fp64 => eval_fsgnj64 op x y
  end.

Definition scalar_fp_sign_instr (fmt : FpWidth) (op : FpSgnjOp)
    (rd rs1 rs2 : freg_id) : ST.instruction :=
  match fmt with
  | Fp32 => ST.F_BIN_TYPE_F_S (ST.Fregidx rs2, ST.Fregidx rs1, ST.Fregidx rd, fp_sail_op_S op)
  | Fp64 => ST.F_BIN_F_TYPE_D (ST.Fregidx rs2, ST.Fregidx rs1, ST.Fregidx rd, fp_sail_op_D op)
  end.

Theorem sail_scalar_fp_sign_body_agrees fallback h s fmt op rd rs1 rs2 :
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  let body := fp_dirty_fd (fp_write_freg s rd value) in
  R_hart h s ->
  exists trace,
    sail_run (with_registers fallback) (Sail.execute (scalar_fp_sign_instr fmt op rd rs1 rs2))
      s Sail.RETIRE_SUCCESS body trace /\
    R_hart (write_freg h rd value) body.
Proof.
  intros value body Hrel.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false). rewrite Hp. destruct (hart_priv h); reflexivity. }
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  assert (Hread : forall r, read_freg h r = sail_fread s r) by exact Hfregs.
  assert (Hbody : R_hart (write_freg h rd value) body)
    by (unfold body; now apply scalar_fp_write_freg_hart_agrees).
  destruct fmt.
  - destruct (execute_F_BIN_TYPE_F_S_agrees fallback h s rd rs1 rs2 op _
      Hfregs Hfcsr Hvirt (fp_sail_sgnj_S_eq_eval op _ _)) as (tr & Hrun & _).
    exists tr. split; [|exact Hbody].
    unfold body, value, scalar_fp_sign_value. now rewrite !Hread.
  - destruct (execute_F_BIN_F_TYPE_D_agrees fallback h s rd rs1 rs2 op _
      Hfregs Hfcsr Hvirt (fp_sail_sgnj_D_eq_eval op _ _)) as (tr & Hrun & _).
    exists tr. split; [|exact Hbody].
    unfold body, value, scalar_fp_sign_value. now rewrite !Hread.
Qed.

(** The source uses its ordinary floating arithmetic evaluator and accrues zero
    flags. The fetch can supply any direct translation and I-cache update. *)
Lemma scalar_fp_sign_source_retires `{FloatOps} cfg irqs mtime h raw
    fmt op rd rs1 rs2 tlb ic txns :
  let fetched := set_icache (set_tlb h tlb) ic in
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_FSgnj fmt op rd rs1 rs2)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_freg fetched rd value) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros fetched value Hwait Hnone Henabled Hfetch.
  assert (Heval : eval_fp_arith_instr h (I_FSgnj fmt op rd rs1 rs2) = Some (fflag_NONE, value)).
  { destruct fmt; reflexivity. }
  assert (Hstep : hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (set_csr (write_freg fetched rd value)
      (accrue_fflags (hart_csr (write_freg fetched rd value)) fflag_NONE))
      (bv_add_Z (hart_pc h) 4))).
  { unfold fetched.
    eapply StepUsing_FP_WriteFreg with (ins := I_FSgnj fmt op rd rs1 rs2);
      [exact Hwait | exact Hnone | exact Hfetch | exact Henabled | reflexivity |].
    exact (or_introl Heval). }
  rewrite scalar_fp_accrue_none in Hstep.
  assert (Hcsr : set_csr (write_freg fetched rd value) (hart_csr (write_freg fetched rd value)) =
    write_freg fetched rd value).
  { destruct (write_freg fetched rd value); reflexivity. }
  now rewrite Hcsr in Hstep.
Qed.

Lemma scalar_fp_sign_postlude_agrees h s fmt op rd rs1 rs2 :
  let value := scalar_fp_sign_value fmt op (read_freg h rs1) (read_freg h rs2) in
  let body := fp_dirty_fd (fp_write_freg s rd value) in
  R_hart h s ->
  clock_gate s (ST.register_lookup ClockBridge.sail_priv_reg s) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  R_hart (retire_to (write_freg h rd value) (sail_nextpc s))
    (tick_clock_state (successful_try_step_state body)).
Proof.
  intros value body Hrel Hcy Hir.
  assert (Hbody : R_hart (write_freg h rd value) body)
    by (unfold body; now apply scalar_fp_write_freg_hart_agrees).
  assert (Hframe : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Hm Hf. unfold body. now apply scalar_fp_write_lookup_other. }
  assert (Hnext : sail_nextpc body = sail_nextpc s).
  { unfold sail_nextpc. rewrite Hframe by scalar_fp_fixed_register rd. reflexivity. }
  rewrite <- Hnext.
  apply scalar_retire_to_hart_agrees; [exact Hbody | | |].
  - unfold clock_gate in *. rewrite !Hframe by scalar_fp_fixed_register rd. exact Hcy.
  - rewrite Hframe by scalar_fp_fixed_register rd. exact Hir.
  - exact (R_hart_no_trigger_index _ _ Hbody).
Qed.
