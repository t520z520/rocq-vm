(** * Paired hart instruction bodies for machine mcountinhibit CSRRS/CSRRC *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessMscratchWriteback ScalarAccessMachineStatusWriteHart
  CounterCsrWrite ScalarAccessMachineMcountinhibitRead ScalarAccessMachineMcountinhibitWriteBody
  ScalarAccessCauseModify ScalarAccessCauseModifySource CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp.
From RocqVMProofs.SailEquiv Require SailPostlude CsrBodyMcountinhibit.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.


Local Lemma scalar_mcountinhibit_modify_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM scalar_mcountinhibit_addr v = Some cs' ->
  R_hart (set_csr h cs') (write_mcountinhibit_state s v).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (write_mcountinhibit_state s v)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    unfold write_mcountinhibit_state. rewrite register_lookup_set_other by reflexivity.
    exact Hx. }
  inversion Hwrite; subst cs'; unfold write_mcountinhibit_state; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_same; reflexivity].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other by reflexivity; apply Hfr].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: try solve [destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption].
Qed.

Definition scalar_mcountinhibit_modify_source_insn operand rd immediate clear : Instr :=
  let addr := scalar_mcountinhibit_addr in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_mcountinhibit_modify_csr h operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_mcountinhibit_addr)
    (scalar_cause_modify_value (zext64 (csr_mcountinhibit (hart_csr h)))
      (scalar_status_operand h immediate operand) clear).

Lemma scalar_mcountinhibit_modify_csr_available h operand immediate clear :
  exists cs', scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs'.
Proof.
  unfold scalar_mcountinhibit_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - eexists; reflexivity.
Qed.

Lemma scalar_mcountinhibit_modify_selected h operand immediate clear cs' :
  let old := zext64 (csr_mcountinhibit (hart_csr h)) in
  let src := scalar_status_operand h immediate operand in
  scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' =
    if bool_decide (bv_unsigned operand = 0) then csr_mcountinhibit (hart_csr h)
    else countinhibit_write_value
      (scalar_cause_modify_value old src clear).
Proof.
  cbn zeta. unfold scalar_mcountinhibit_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - intro Hwrite; inversion Hwrite; reflexivity.
Qed.

Theorem scalar_mcountinhibit_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate clear cs' :
  let addr := scalar_mcountinhibit_addr in
  let old := zext64 (csr_mcountinhibit (hart_csr h)) in
  let writeback := scalar_mcountinhibit_csrrw_old h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let do_write := negb (bool_decide (bv_unsigned operand = 0)) in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_mcountinhibit_modify_source_insn operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_csr_to (hart_csr h) addr do_write (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read do_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_mcountinhibit_csrrw_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { unfold addr. destruct do_write; reflexivity. }
  unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_mcountinhibit_modify_source_insn operand rd immediate clear)
    (rd := rd) (src_v := scalar_status_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_mcountinhibit_modify_source_insn, scalar_status_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; reflexivity.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_mcountinhibit_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.

Theorem scalar_doCSR_mcountinhibit_modify_runs fallback s rd src clear (zero : bool) :
  let old := scalar_mcountinhibit_lookup s in
  let op := scalar_cause_modify_op clear in
  let value := scalar_cause_modify_value old src clear in
  let changed := if zero then s else write_mcountinhibit_state s value in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_mcountinhibit_addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr.
Proof.
  intros old op value changed Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_read_mcountinhibit_exact fallback s) as (tr & Hr).
  destruct (sail_write_mcountinhibit_exact fallback s value) as (tw & Hw).
  destruct (sail_wX_bits_runs fallback changed rd old) as (tx & Hx).
  assert (Hcheck : forall access,
    Sail.check_CSR_result scalar_mcountinhibit_addr ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct access; vm_compute; reflexivity).
  pose proof CsrBodyMcountinhibit.eq_vec_mcountinhibit_344 as H344.
  pose proof CsrBodyMcountinhibit.eq_vec_mcountinhibit_144 as H144.
  fold scalar_mcountinhibit_addr in H344, H144, Hw.
  unfold Sail.doCSR, changed in *.
  destruct zero.
  - assert (Haccess : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true =
      ST.CSRRead) by (destruct clear; reflexivity).
    rewrite Haccess.
    exists (tp ++ tp ++ tr ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
  - assert (Haccess : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
      ST.CSRReadWrite) by (destruct clear; reflexivity).
    rewrite Haccess.
    exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta.
    unfold value, op, scalar_cause_modify_op, scalar_cause_modify_value in *.
    destruct clear.
    all: eapply sail_run_bind; [exact Hw|].
    all: cbn beta iota zeta; eapply sail_run_bind; [exact Hx|constructor].
Qed.

Theorem scalar_sail_mcountinhibit_modify_hart_body board mem h s (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_mcountinhibit_addr in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_mcountinhibit_csrrw_old h rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else ST.register_set sail_mcountinhibit_reg (csr_mcountinhibit cs') s in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero changed body instruction Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  set (old := zext64 (csr_mcountinhibit (hart_csr h))).
  assert (Hold : scalar_mcountinhibit_lookup s = old).
  { pose proof (R_hart_counter_inhibit _ _ Hrel) as Hinh.
    unfold old, scalar_mcountinhibit_lookup, R_counter_inhibit in *.
    now rewrite <- Hinh. }
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_status_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_mcountinhibit_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_mcountinhibit_modify_selected _ _ _ _ _ Hwrite) as Hselected.
  change (csr_mcountinhibit cs' = if zero then csr_mcountinhibit (hart_csr h)
    else countinhibit_write_value
      (scalar_cause_modify_value old (scalar_status_operand h immediate operand) clear))
    in Hselected.
  destruct (scalar_doCSR_mcountinhibit_modify_runs reject_effects s rd src clear zero Hpriv)
    as (tdo & Hdo).
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else write_mcountinhibit_state s
      (scalar_cause_modify_value (scalar_mcountinhibit_lookup s) src clear)) rd
      (scalar_mcountinhibit_lookup s)) tdo) in Hdo.
  assert (Hbody : sail_xwrite (if zero then s else write_mcountinhibit_state s
    (scalar_cause_modify_value (scalar_mcountinhibit_lookup s) src clear)) rd
    (scalar_mcountinhibit_lookup s) = body).
  { unfold body, changed, write_mcountinhibit_state.
    rewrite Hold, Hsrc, Hselected. destruct zero; apply Hwb. }
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
      { unfold zero. apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, bool_decide_eq_true.
        split; [intros ->; reflexivity | intro Hzero; apply bv_eq; exact Hzero]. }
      apply (execute_csr_imm_from_doCSR reject_effects s addr operand rd op body tdo).
      rewrite Htest. exact Hdo.
    - assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
        by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
      apply (execute_csr_reg_from_doCSR reject_effects s addr operand rd op body tdo).
      change (sail_run (with_registers reject_effects)
        (Sail.doCSR addr (sail_xread s operand) (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
            (Instances.generic_eq (ST.Regidx operand) Sail.zreg)))
        s Sail.RETIRE_SUCCESS body tdo).
      rewrite Htest. exact Hdo. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg.
      unfold scalar_mcountinhibit_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * pose proof (scalar_mcountinhibit_modify_set_hart_frame _ _ _ _ Hrel Hwrite) as Hframe.
        rewrite Hselected. exact Hframe.
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. reflexivity.
Qed.
