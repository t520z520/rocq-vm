(** * Machine set and clear operations on menvcfg *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp PrivEquiv_MretSret CsrEquiv_DecodeMscratch ScalarAccessCauseModify
  ScalarAccessCauseModifySource ScalarAccessMscratchWriteback SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition MisaPreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMenvcfgWriteMask ScalarAccessMachineMenvcfgWriteBody.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_menvcfg_modify_source_insn operand rd immediate clear : Instr :=
  let addr := scalar_menvcfg_addr in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_menvcfg_modify_csr h operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_menvcfg_addr)
    (scalar_cause_modify_value (csr_menvcfg (hart_csr h))
      (scalar_menvcfg_operand h immediate operand) clear).

Local Lemma scalar_menvcfg_write_exists cs value :
  exists cs', csr_write cs PrivM (scalar_menvcfg_addr) value = Some cs'.
Proof.
  eexists; reflexivity.
Qed.

Lemma scalar_menvcfg_modify_csr_available h operand immediate clear :
  exists cs', scalar_menvcfg_modify_csr h operand immediate clear = Some cs'.
Proof.
  unfold scalar_menvcfg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - apply scalar_menvcfg_write_exists.
Qed.

Lemma scalar_menvcfg_modify_csr_frame h operand immediate clear cs' :
  scalar_menvcfg_modify_csr h operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h).
Proof.
  unfold scalar_menvcfg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - intro Hwrite. inversion Hwrite. repeat split.
Qed.

Lemma scalar_menvcfg_modify_selected h operand immediate clear cs' :
  let old := csr_menvcfg (hart_csr h) in
  let src := scalar_menvcfg_operand h immediate operand in
  scalar_menvcfg_modify_csr h operand immediate clear = Some cs' ->
  csr_menvcfg cs' =
    if bool_decide (bv_unsigned operand = 0) then old else bv_and (scalar_cause_modify_value old src clear) menvcfg_writable_mask.
Proof.
  cbn zeta. unfold scalar_menvcfg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - intro Hwrite; inversion Hwrite; reflexivity.
Qed.

Theorem scalar_doCSR_menvcfg_modify_runs fallback s rd src clear zero :
  let old := ST.register_lookup scalar_menvcfg_reg s in
  let op := scalar_cause_modify_op clear in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_menvcfg_fiom_stce_only old ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_U) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_menvcfg_addr) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (if zero then sail_xwrite s rd old
     else sail_xwrite (ST.register_set scalar_menvcfg_reg (bv_and (scalar_cause_modify_value old src clear) menvcfg_writable_mask) s) rd old) tr.
Proof.
  cbn zeta. intros Hpriv Hguard HS.
  pose proof (doCSR_sup_csrrs_machine (scalar_menvcfg_addr) (ST.menvcfg)
    (fun _ value => bv_and value menvcfg_writable_mask) fallback s rd src zero (ST.register_lookup scalar_menvcfg_reg s) Hpriv
    ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_addr_not_mip
    ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_addr_not_sip
    (fun access => sail_machine_menvcfg_check_runs fallback s access HS)
    (sail_read_menvcfg_exact fallback s)
    (fun value => ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_write_runs fallback s value Hguard)) as Hset.
  pose proof (doCSR_sup_csrrc_machine (scalar_menvcfg_addr) (ST.menvcfg)
    (fun _ value => bv_and value menvcfg_writable_mask) fallback s rd src zero (ST.register_lookup scalar_menvcfg_reg s) Hpriv
    ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_addr_not_mip
    ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_addr_not_sip
    (fun access => sail_machine_menvcfg_check_runs fallback s access HS)
    (sail_read_menvcfg_exact fallback s)
    (fun value => ScalarAccessMachineMenvcfgWriteBody.scalar_menvcfg_write_runs fallback s value Hguard)) as Hclear.
  destruct clear; [exact Hclear | exact Hset].
Qed.

Definition scalar_menvcfg_modify_after h (operand : reg_id) mtime cs' : CsrState :=
  if bool_decide (bv_unsigned operand = 0) then cs'
  else csr_latch_stip_on_stce_disable scalar_menvcfg_addr mtime (hart_csr h) cs'.

Lemma scalar_menvcfg_modify_after_value h operand mtime cs' :
  csr_menvcfg (scalar_menvcfg_modify_after h operand mtime cs') = csr_menvcfg cs'.
Proof.
  unfold scalar_menvcfg_modify_after, csr_latch_stip_on_stce_disable.
  destruct (bool_decide (bv_unsigned operand = 0)); [reflexivity |].
  destruct (_ && _); reflexivity.
Qed.

Theorem scalar_menvcfg_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate clear cs' :
  let addr := scalar_menvcfg_addr in
  let old := csr_menvcfg (hart_csr h) in
  let writeback := scalar_csrrw_menvcfg_old h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let after := scalar_menvcfg_modify_after h operand mtime cs' in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_menvcfg_modify_csr h operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_menvcfg_modify_source_insn operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read after) rd writeback) next).
Proof.
  intros addr old writeback h_read after next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read after) rd writeback = write_xreg (set_csr h_read after) rd old).
  { unfold writeback, scalar_csrrw_menvcfg_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read after) rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_menvcfg_modify_csr_frame _ _ _ _ _ Hwrite)) as Hcount.
    assert (Hafter_count : csr_mcountinhibit after = csr_mcountinhibit (hart_csr h)).
    { unfold after, scalar_menvcfg_modify_after, csr_latch_stip_on_stce_disable.
      destruct (bool_decide (bv_unsigned operand = 0)); [exact Hcount |].
      destruct (_ && _); exact Hcount. }
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hafter_count.
    unfold addr. destruct do_write; reflexivity. }
  assert (Hlatch : after = if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs').
  { unfold after, scalar_menvcfg_modify_after, do_write, addr.
    destruct (bool_decide (bv_unsigned operand = 0)); reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_menvcfg_modify_source_insn operand rd immediate clear)
    (rd := rd) (src_v := scalar_menvcfg_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_menvcfg_modify_source_insn, scalar_menvcfg_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessMachineMenvcfgWriteBody.scalar_read_menvcfg_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_menvcfg_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
