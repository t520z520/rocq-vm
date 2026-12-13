(** * Machine set and clear operations on mtvec and stvec *)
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessTvecWrite.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_tvec_modify_source_insn supervisor operand rd immediate clear : Instr :=
  let addr := scalar_tvec_addr supervisor in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_tvec_modify_csr h supervisor operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_tvec_addr supervisor)
    (scalar_cause_modify_value (scalar_tvec_get (hart_csr h) supervisor)
      (scalar_tvec_operand h immediate operand) clear).

Local Lemma scalar_tvec_write_exists cs supervisor value :
  exists cs', csr_write cs PrivM (scalar_tvec_addr supervisor) value = Some cs'.
Proof.
  destruct supervisor; eexists; reflexivity.
Qed.

Lemma scalar_tvec_modify_csr_available h supervisor operand immediate clear :
  exists cs', scalar_tvec_modify_csr h supervisor operand immediate clear = Some cs'.
Proof.
  unfold scalar_tvec_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - apply scalar_tvec_write_exists.
Qed.

Lemma scalar_tvec_modify_csr_frame h supervisor operand immediate clear cs' :
  scalar_tvec_modify_csr h supervisor operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_tvec_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - apply ScalarAccessTvecWrite.scalar_tvec_csr_frame.
Qed.

Lemma scalar_tvec_modify_selected h supervisor operand immediate clear cs' :
  let old := scalar_tvec_get (hart_csr h) supervisor in
  let src := scalar_tvec_operand h immediate operand in
  scalar_tvec_modify_csr h supervisor operand immediate clear = Some cs' ->
  scalar_tvec_get cs' supervisor =
    if bool_decide (bv_unsigned operand = 0) then old else legalize_xtvec old (scalar_cause_modify_value old src clear).
Proof.
  cbn zeta. unfold scalar_tvec_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - apply scalar_source_tvec_write_value.
Qed.

Theorem scalar_doCSR_tvec_modify_runs fallback s supervisor rd src clear zero :
  let old := scalar_tvec_lookup s supervisor in
  let op := scalar_cause_modify_op clear in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit old 1 = false ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_tvec_addr supervisor) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (if zero then sail_xwrite s rd old
     else sail_xwrite (scalar_tvec_set s supervisor (legalize_xtvec old (scalar_cause_modify_value old src clear))) rd old) tr.
Proof.
  cbn zeta. intros Hpriv Hmode HS.
  pose proof (doCSR_sup_csrrs_machine (scalar_tvec_addr supervisor) (scalar_tvec_reg supervisor)
    legalize_xtvec fallback s rd src zero (scalar_tvec_lookup s supervisor) Hpriv
    (ScalarAccessTvecWrite.scalar_tvec_addr_not_mip supervisor)
    (ScalarAccessTvecWrite.scalar_tvec_addr_not_sip supervisor)
    (fun access => ScalarAccessTvecWrite.scalar_tvec_csr_check_runs fallback s supervisor access HS)
    (ScalarAccessTvecWrite.scalar_tvec_read_runs fallback s supervisor Hpriv)
    (ScalarAccessTvecWrite.scalar_tvec_write_runs fallback s supervisor Hpriv Hmode)) as Hset.
  pose proof (doCSR_sup_csrrc_machine (scalar_tvec_addr supervisor) (scalar_tvec_reg supervisor)
    legalize_xtvec fallback s rd src zero (scalar_tvec_lookup s supervisor) Hpriv
    (ScalarAccessTvecWrite.scalar_tvec_addr_not_mip supervisor)
    (ScalarAccessTvecWrite.scalar_tvec_addr_not_sip supervisor)
    (fun access => ScalarAccessTvecWrite.scalar_tvec_csr_check_runs fallback s supervisor access HS)
    (ScalarAccessTvecWrite.scalar_tvec_read_runs fallback s supervisor Hpriv)
    (ScalarAccessTvecWrite.scalar_tvec_write_runs fallback s supervisor Hpriv Hmode)) as Hclear.
  destruct clear; [exact Hclear | exact Hset].
Qed.

Theorem scalar_tvec_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate clear cs' :
  let addr := scalar_tvec_addr supervisor in
  let old := scalar_tvec_get (hart_csr h) supervisor in
  let writeback := scalar_csrrw_tvec_old h supervisor rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_tvec_modify_csr h supervisor operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_tvec_modify_source_insn supervisor operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_csrrw_tvec_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_tvec_modify_csr_frame _ _ _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct do_write, supervisor; reflexivity. }
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { unfold addr. destruct do_write, supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_tvec_modify_source_insn supervisor operand rd immediate clear)
    (rd := rd) (src_v := scalar_tvec_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_tvec_modify_source_insn, scalar_tvec_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessTvecWrite.scalar_read_tvec_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_tvec_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
