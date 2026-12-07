(** * Machine set and clear operations on mideleg *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv MachineRegisterEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SepcScause PrivEquiv_MretSret CsrEquiv_DecodeMscratch ScalarAccessCauseModify
  ScalarAccessCauseModifySource ScalarAccessMscratchWriteback SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition MisaPreservation ScalarAccessMidelegGeneralMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMidelegWrite.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_mideleg_modify_source_insn operand rd immediate clear : Instr :=
  let addr := trap_mideleg_addr in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_mideleg_modify_value h operand immediate clear : word64 :=
  scalar_cause_modify_value (csr_mideleg (hart_csr h))
    (scalar_mideleg_operand h immediate operand) clear.

Definition scalar_mideleg_modify_guard h operand immediate clear : Prop :=
  bv_unsigned operand <> 0 ->
  bv_bit (scalar_mideleg_modify_value h operand immediate clear) 13 = false.

Definition scalar_mideleg_modify_sail_value s operand (immediate : bool) clear : word64 :=
  scalar_cause_modify_value (scalar_mideleg_lookup s)
    (if immediate then zext64 operand else sail_xread s operand) clear.

Lemma scalar_mideleg_modify_sail_value_agrees h s operand immediate clear :
  R_hart h s ->
  scalar_mideleg_modify_sail_value s operand immediate clear =
    scalar_mideleg_modify_value h operand immediate clear.
Proof.
  intro Hrel.
  unfold scalar_mideleg_modify_sail_value, scalar_mideleg_modify_value,
    scalar_mideleg_lookup, trap_mideleg_reg, scalar_mideleg_operand.
  rewrite (R_mc_mideleg _ _ (R_hart_machine_csrs _ _ Hrel)).
  destruct immediate; [reflexivity|].
  now rewrite (R_hart_xregs _ _ Hrel operand).
Qed.

Definition scalar_mideleg_modify_csr h operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (trap_mideleg_addr)
    (scalar_mideleg_modify_value h operand immediate clear).

Lemma scalar_mideleg_modify_csr_available h operand immediate clear :
  exists cs', scalar_mideleg_modify_csr h operand immediate clear = Some cs'.
Proof.
  unfold scalar_mideleg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)); eexists; reflexivity.
Qed.

Lemma scalar_mideleg_modify_csr_frame h operand immediate clear cs' :
  scalar_mideleg_modify_csr h operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_mideleg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - apply ScalarAccessMidelegWrite.scalar_mideleg_csr_frame.
Qed.

Lemma scalar_mideleg_modify_selected h operand immediate clear cs' :
  let old := csr_mideleg (hart_csr h) in
  let src := scalar_mideleg_operand h immediate operand in
  scalar_mideleg_modify_csr h operand immediate clear = Some cs' ->
  csr_mideleg cs' =
    if bool_decide (bv_unsigned operand = 0) then old else bv_and (scalar_cause_modify_value old src clear) (Z_to_bv 64 0x2222).
Proof.
  cbn zeta. unfold scalar_mideleg_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - apply scalar_source_mideleg_write_value.
Qed.

Theorem scalar_doCSR_mideleg_modify_runs fallback s rd src clear zero :
  let old := scalar_mideleg_lookup s in
  let op := scalar_cause_modify_op clear in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR trap_mideleg_addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (if zero then sail_xwrite s rd old
     else sail_xwrite (scalar_mideleg_set s
       (bv_and (scalar_cause_modify_value old src clear) (Z_to_bv 64 0x222))) rd old) tr.
Proof.
  cbn zeta. intros Hpriv HS.
  assert (Hw : forall v, exists f tr,
    sail_run (with_registers fallback) (Sail.write_CSR trap_mideleg_addr v) s
      (@Values.Ok word64 unit f)
      (scalar_mideleg_set s (bv_and v (Z_to_bv 64 0x222))) tr).
  { intro v. destruct (sail_write_mideleg_result_masked_0x222 fallback s v HS) as [tr Hrun].
    exists (bv_and v (Z_to_bv 64 0x222)), tr. exact Hrun. }
  destruct clear.
  - exact (doCSR_trap_csrrc_machine trap_mideleg_addr ST.mideleg
      (fun _ v => bv_and v (Z_to_bv 64 0x222)) fallback s rd src zero
      (scalar_mideleg_lookup s) Hpriv ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) (fun access => check_CSR_mideleg_machine_runs fallback s access HS)
      (sail_read_mideleg_exact fallback s) Hw).
  - exact (doCSR_trap_csrrs_machine trap_mideleg_addr ST.mideleg
      (fun _ v => bv_and v (Z_to_bv 64 0x222)) fallback s rd src zero
      (scalar_mideleg_lookup s) Hpriv ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) (fun access => check_CSR_mideleg_machine_runs fallback s access HS)
      (sail_read_mideleg_exact fallback s) Hw).
Qed.

Theorem scalar_mideleg_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd immediate clear cs' :
  let addr := trap_mideleg_addr in
  let old := csr_mideleg (hart_csr h) in
  let writeback := scalar_csrrw_mideleg_old h rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_mideleg_modify_csr h operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_mideleg_modify_source_insn operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_csrrw_mideleg_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_mideleg_modify_csr_frame _ _ _ _ _ Hwrite)) as Hcount.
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
    (ins := scalar_mideleg_modify_source_insn operand rd immediate clear)
    (rd := rd) (src_v := scalar_mideleg_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_mideleg_modify_source_insn, scalar_mideleg_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessMidelegWrite.scalar_read_mideleg_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_mideleg_modify_csr, scalar_mideleg_modify_value, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
