(** * Machine set and clear operations on mie *)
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessMieGeneralMask ScalarAccessMieWriteBody.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_mie_modify_source_insn operand rd immediate clear : Instr :=
  let addr := trap_mie_addr in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_mie_modify_csr h operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (trap_mie_addr)
    (scalar_cause_modify_value (csr_mie (hart_csr h))
      (scalar_mie_operand h immediate operand) clear).

Local Lemma scalar_mie_write_exists cs value :
  exists cs', csr_write cs PrivM (trap_mie_addr) value = Some cs'.
Proof.
  eexists; reflexivity.
Qed.

Lemma scalar_mie_modify_csr_available h operand immediate clear :
  exists cs', scalar_mie_modify_csr h operand immediate clear = Some cs'.
Proof.
  unfold scalar_mie_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - apply scalar_mie_write_exists.
Qed.

Lemma scalar_mie_modify_csr_frame h operand immediate clear cs' :
  scalar_mie_modify_csr h operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_mie_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - intro Hwrite. inversion Hwrite. repeat split.
Qed.

Lemma scalar_mie_modify_selected h operand immediate clear cs' :
  let old := csr_mie (hart_csr h) in
  let src := scalar_mie_operand h immediate operand in
  scalar_mie_modify_csr h operand immediate clear = Some cs' ->
  csr_mie cs' =
    if bool_decide (bv_unsigned operand = 0) then old else bv_and (scalar_cause_modify_value old src clear) mie_mask.
Proof.
  cbn zeta. unfold scalar_mie_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - apply scalar_source_mie_write_value.
Qed.

Theorem scalar_doCSR_mie_modify_runs fallback s rd src clear zero :
  let old := ST.register_lookup trap_mie_reg s in
  let op := scalar_cause_modify_op clear in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mie_write_old_supported old ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (trap_mie_addr) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (if zero then sail_xwrite s rd old
     else sail_xwrite (ST.register_set trap_mie_reg (bv_and (scalar_cause_modify_value old src clear) mie_mask) s) rd old) tr.
Proof.
  cbn zeta. intros Hpriv Hsupported HS.
  pose proof (doCSR_sup_csrrs_machine (trap_mie_addr) (ST.mie)
    (fun _ value => bv_and value mie_mask) fallback s rd src zero (ST.register_lookup trap_mie_reg s) Hpriv
    ScalarAccessMieWriteBody.scalar_mie_addr_not_mip
    ScalarAccessMieWriteBody.scalar_mie_addr_not_sip
    (fun access => check_CSR_result_trap_always_ok_runs fallback s _ _
      ltac:(destruct access; [apply check_CSR_mie_machine_read | apply check_CSR_mie_machine_write | apply check_CSR_mie_machine_rw]))
    (sail_read_mie_exact fallback s)
    (fun value => ScalarAccessMieWriteBody.scalar_mie_write_runs fallback s value Hsupported HS)) as Hset.
  pose proof (doCSR_sup_csrrc_machine (trap_mie_addr) (ST.mie)
    (fun _ value => bv_and value mie_mask) fallback s rd src zero (ST.register_lookup trap_mie_reg s) Hpriv
    ScalarAccessMieWriteBody.scalar_mie_addr_not_mip
    ScalarAccessMieWriteBody.scalar_mie_addr_not_sip
    (fun access => check_CSR_result_trap_always_ok_runs fallback s _ _
      ltac:(destruct access; [apply check_CSR_mie_machine_read | apply check_CSR_mie_machine_write | apply check_CSR_mie_machine_rw]))
    (sail_read_mie_exact fallback s)
    (fun value => ScalarAccessMieWriteBody.scalar_mie_write_runs fallback s value Hsupported HS)) as Hclear.
  destruct clear; [exact Hclear | exact Hset].
Qed.

Theorem scalar_mie_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate clear cs' :
  let addr := trap_mie_addr in
  let old := csr_mie (hart_csr h) in
  let writeback := scalar_csrrw_mie_old h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_mie_modify_csr h operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_mie_modify_source_insn operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_csrrw_mie_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_mie_modify_csr_frame _ _ _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct do_write; reflexivity. }
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { unfold addr. destruct do_write; reflexivity. }
  rewrite <- Hretire. unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_mie_modify_source_insn operand rd immediate clear)
    (rd := rd) (src_v := scalar_mie_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_mie_modify_source_insn, scalar_mie_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessMieWriteBody.scalar_read_mie_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_mie_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
