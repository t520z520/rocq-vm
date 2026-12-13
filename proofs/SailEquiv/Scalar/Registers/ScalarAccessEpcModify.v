(** * Machine set and clear operations on mepc and sepc *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SepcScause PrivEquiv_MretSret CsrEquiv_DecodeMscratch ScalarAccessCauseModify
  ScalarAccessCauseModifySource ScalarAccessMscratchWriteback SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition MisaPreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessEpcWrite.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_epc_modify_source_insn supervisor operand rd immediate clear : Instr :=
  let addr := scalar_epc_addr supervisor in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_epc_modify_csr h supervisor operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_epc_addr supervisor)
    (scalar_cause_modify_value (scalar_epc_get (hart_csr h) supervisor)
      (scalar_epc_operand h immediate operand) clear).

Lemma scalar_epc_modify_csr_available h supervisor operand immediate clear :
  exists cs', scalar_epc_modify_csr h supervisor operand immediate clear = Some cs'.
Proof.
  unfold scalar_epc_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)); destruct supervisor; eexists; reflexivity.
Qed.

Lemma scalar_epc_modify_csr_frame h supervisor operand immediate clear cs' :
  scalar_epc_modify_csr h supervisor operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_epc_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - apply ScalarAccessEpcWrite.scalar_epc_csr_frame.
Qed.

Lemma scalar_epc_modify_selected h supervisor operand immediate clear cs' :
  let old := scalar_epc_get (hart_csr h) supervisor in
  let src := scalar_epc_operand h immediate operand in
  scalar_epc_modify_csr h supervisor operand immediate clear = Some cs' ->
  scalar_epc_get cs' supervisor =
    if bool_decide (bv_unsigned operand = 0) then old else legalize_epc (scalar_cause_modify_value old src clear).
Proof.
  cbn zeta. unfold scalar_epc_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - apply scalar_source_epc_write_value.
Qed.

Theorem scalar_doCSR_epc_modify_runs fallback s supervisor rd src clear zero :
  let old := scalar_epc_lookup s supervisor in
  let op := scalar_cause_modify_op clear in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) old ->
  (supervisor = true -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_epc_addr supervisor) src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (if zero then sail_xwrite s rd old
     else sail_xwrite (scalar_epc_set s supervisor (legalize_epc (scalar_cause_modify_value old src clear))) rd old) tr.
Proof.
  cbn zeta. intros Hpriv Halign HS. destruct supervisor.
  - destruct clear.
    + exact (doCSR_csrrc_sepc_machine fallback s rd src zero Hpriv Halign (HS eq_refl)).
    + exact (doCSR_csrrs_sepc_machine fallback s rd src zero Hpriv Halign (HS eq_refl)).
  - assert (Hw : forall v, exists f tr,
      sail_run (with_registers fallback) (Sail.write_CSR trap_mepc_addr v) s
      (@Values.Ok word64 unit f) (ST.register_set trap_mepc_reg (legalize_epc v) s) tr).
    { intro v. destruct (sail_write_mepc_exact fallback s v) as [tr Hrun].
      exists (legalize_epc v), tr. exact Hrun. }
    pose proof (doCSR_trap_csrrs_machine trap_mepc_addr ST.mepc (fun _ v => legalize_epc v)
      fallback s rd src zero (scalar_epc_lookup s false) Hpriv
      ScalarAccessEpcWrite.scalar_mepc_addr_not_mip ScalarAccessEpcWrite.scalar_mepc_addr_not_sip
      (ScalarAccessEpcWrite.scalar_mepc_csr_check_runs fallback s) (sail_read_mepc_exact fallback s Halign) Hw) as Hset.
    pose proof (doCSR_trap_csrrc_machine trap_mepc_addr ST.mepc (fun _ v => legalize_epc v)
      fallback s rd src zero (scalar_epc_lookup s false) Hpriv
      ScalarAccessEpcWrite.scalar_mepc_addr_not_mip ScalarAccessEpcWrite.scalar_mepc_addr_not_sip
      (ScalarAccessEpcWrite.scalar_mepc_csr_check_runs fallback s) (sail_read_mepc_exact fallback s Halign) Hw) as Hclear.
    destruct clear; [exact Hclear | exact Hset].
Qed.

Theorem scalar_epc_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate clear cs' :
  let addr := scalar_epc_addr supervisor in
  let old := scalar_epc_get (hart_csr h) supervisor in
  let writeback := scalar_csrrw_epc_old h supervisor rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_epc_modify_csr h supervisor operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_epc_modify_source_insn supervisor operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_csrrw_epc_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_epc_modify_csr_frame _ _ _ _ _ _ Hwrite)) as Hcount.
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
    (ins := scalar_epc_modify_source_insn supervisor operand rd immediate clear)
    (rd := rd) (src_v := scalar_epc_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_epc_modify_source_insn, scalar_epc_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessEpcWrite.scalar_read_epc_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_epc_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
