(** * Machine register-form and immediate operations at mscratch and sscratch *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_SupervisorRw
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv FloatEquiv_Freg
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition Sv39EquivPmpScan MisaPreservation
  ScalarAccessMscratchWriteback.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_scratch_addr (supervisor : bool) : csr_addr :=
  if supervisor then plain_sscratch_addr else plain_mscratch_addr.

Definition scalar_scratch_get (cs : CsrState) (supervisor : bool) : word64 :=
  if supervisor then csr_sscratch cs else csr_mscratch cs.

Definition scalar_scratch_lookup s supervisor : word64 :=
  match supervisor with
  | true => ST.register_lookup plain_sscratch_reg s
  | false => ST.register_lookup plain_mscratch_reg s
  end.

Definition scalar_scratch_set s (supervisor : bool) (v : word64) : ST.regstate :=
  if supervisor then ST.register_set plain_sscratch_reg v s
  else ST.register_set plain_mscratch_reg v s.

Definition scalar_scratch_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_scratch_writes (op : ST.csrop) (zero : bool) : bool :=
  match op with ST.CSRRW => true | _ => negb zero end.

Definition scalar_scratch_source_insn supervisor operand rd immediate op : Instr :=
  if immediate : bool then I_CSRImm (vm_csrop op) rd operand (scalar_scratch_addr supervisor)
  else I_CSRReg (vm_csrop op) rd operand (scalar_scratch_addr supervisor).

Definition scalar_scratch_update h supervisor operand immediate op : word64 :=
  csr_write_val op (scalar_scratch_get (hart_csr h) supervisor) (scalar_scratch_operand h immediate operand).

Definition scalar_scratch_csr h supervisor operand immediate op : option CsrState :=
  if scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0))
  then csr_write (hart_csr h) PrivM (scalar_scratch_addr supervisor) (scalar_scratch_update h supervisor operand immediate op)
  else Some (hart_csr h).

Definition scalar_scratch_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else scalar_scratch_get (hart_csr h) supervisor.

Lemma scalar_scratch_csr_available h supervisor operand immediate op :
  exists cs', scalar_scratch_csr h supervisor operand immediate op = Some cs'.
Proof.
  unfold scalar_scratch_csr.
  destruct supervisor; destruct (scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0)));
    eexists; reflexivity.
Qed.

Lemma scalar_scratch_csr_frame h supervisor operand immediate op cs' :
  scalar_scratch_csr h supervisor operand immediate op = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_scratch_csr.
  destruct supervisor; destruct (scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0))); intros H;
    inversion H; repeat split.
Qed.

Lemma scalar_scratch_csr_selected h supervisor operand immediate op cs' :
  scalar_scratch_csr h supervisor operand immediate op = Some cs' ->
  scalar_scratch_get cs' supervisor = if scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0)) then
    scalar_scratch_update h supervisor operand immediate op else scalar_scratch_get (hart_csr h) supervisor.
Proof.
  unfold scalar_scratch_csr.
  destruct supervisor; destruct (scalar_scratch_writes op (bool_decide (bv_unsigned operand = 0))); intros H;
    inversion H; reflexivity.
Qed.

Local Lemma scalar_scratch_xwrite_mask s rd old :
  sail_xwrite s rd (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64 else old) =
  sail_xwrite s rd old.
Proof.
  assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
    by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
  rewrite Hrd. destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
  apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
  unfold sail_xwrite. now rewrite Hzero.
Qed.

Theorem scalar_doCSR_scratch_runs fallback s supervisor rd src op zero :
  let old := scalar_scratch_lookup s supervisor in
  let next := if scalar_scratch_writes op zero then
    scalar_scratch_set s supervisor (csr_write_val op old src) else s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_scratch_addr supervisor) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite next rd old) tr.
Proof.
  cbn zeta. intros Hpriv HS. destruct supervisor.
  - specialize (HS eq_refl). destruct op;
      cbn [scalar_scratch_writes csr_write_val scalar_scratch_set scalar_scratch_lookup].
    + destruct (doCSR_csrrw_sscratch_machine fallback s rd src zero Hpriv HS) as (tr & Hrun).
      exists tr. rewrite <- (scalar_scratch_xwrite_mask
        (ST.register_set plain_sscratch_reg src s) rd (ST.register_lookup plain_sscratch_reg s)).
      destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
    + destruct (doCSR_csrrs_sscratch_machine fallback s rd src zero Hpriv HS) as (tr & Hrun).
      exists tr. destruct zero; exact Hrun.
    + destruct (doCSR_csrrc_sscratch_machine fallback s rd src zero Hpriv HS) as (tr & Hrun).
      exists tr. destruct zero; exact Hrun.
  - destruct op; cbn [scalar_scratch_writes csr_write_val scalar_scratch_set scalar_scratch_lookup].
    + destruct (doCSR_csrrw_mscratch_machine fallback s rd src zero Hpriv) as (tr & Hrun).
      exists tr. rewrite <- (scalar_scratch_xwrite_mask
        (ST.register_set plain_mscratch_reg src s) rd (ST.register_lookup plain_mscratch_reg s)).
      destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
    + destruct (doCSR_csrrs_mscratch_machine fallback s rd src zero Hpriv) as (tr & Hrun).
      exists tr. destruct zero; exact Hrun.
    + destruct (doCSR_csrrc_mscratch_machine fallback s rd src zero Hpriv) as (tr & Hrun).
      exists tr. destruct zero; exact Hrun.
Qed.

Local Lemma scalar_sscratch_lookup_xreg_other r x :
  sail_xreg r = Some x -> ST.register_beq (ST.R_bitvector_64 x) plain_sscratch_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  cbn [plain_sscratch_reg ST.num_of_register_bitvector_64]. lia.
Qed.

Local Lemma scalar_sscratch_set_hart_frame h s v cs' :
  R_hart h s -> csr_write (hart_csr h) PrivM plain_sscratch_addr v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set plain_sscratch_reg v s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  pose proof (R_supervisor_csrs_sscratch_write _ _ _ _ Hsc Hwrite) as Hsc'.
  assert (Hx' : R_xregs (set_csr h cs') (ST.register_set plain_sscratch_reg v s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_sscratch_lookup_xreg_other with (r := r).
    exact Hx. }
  inversion Hwrite; subst cs'; constructor.
  all: try solve [exact Hx']. all: try solve [exact Hsc'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [plain_sscratch_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Lemma scalar_scratch_hart_lookup h s supervisor :
  R_hart h s -> scalar_scratch_lookup s supervisor = scalar_scratch_get (hart_csr h) supervisor.
Proof. intro Hrel. destruct supervisor; [exact (R_hart_sscratch _ _ Hrel) | exact (R_hart_mscratch _ _ Hrel)]. Qed.

Lemma scalar_scratch_set_hart_frame h s supervisor v cs' :
  R_hart h s -> csr_write (hart_csr h) PrivM (scalar_scratch_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_scratch_set s supervisor v).
Proof. destruct supervisor; [apply scalar_sscratch_set_hart_frame | apply R_hart_mscratch_write]. Qed.
