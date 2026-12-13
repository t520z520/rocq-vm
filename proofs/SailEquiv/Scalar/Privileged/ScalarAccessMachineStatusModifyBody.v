(** * Paired hart instruction bodies for configured machine status CSRRS/CSRRC *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_Mstatus CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback BoardMstatusWriteProfile
  BoardMstatusSdPreservation ScalarMstatusModePreservation ScalarAccessMachineStatusWriteBody
  ScalarAccessMachineStatusWriteHart ScalarAccessCauseModify ScalarAccessCauseModifySource.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_status_modify_source_insn supervisor operand rd immediate clear : Instr :=
  let addr := scalar_machine_status_addr supervisor in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_status_modify_csr h supervisor operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_machine_status_addr supervisor)
    (scalar_cause_modify_value (scalar_machine_status_read_value supervisor (csr_mstatus (hart_csr h)))
      (scalar_status_operand h immediate operand) clear).

Lemma scalar_status_modify_csr_available h supervisor operand immediate clear :
  exists cs', scalar_status_modify_csr h supervisor operand immediate clear = Some cs'.
Proof.
  unfold scalar_status_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - destruct supervisor; eexists; reflexivity.
Qed.

Lemma scalar_status_modify_csr_frame h supervisor operand immediate clear cs' :
  scalar_status_modify_csr h supervisor operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_status_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - destruct supervisor; intro Hwrite; inversion Hwrite; repeat split.
Qed.

Lemma scalar_status_modify_selected h supervisor operand immediate clear cs' :
  let old := scalar_machine_status_read_value supervisor (csr_mstatus (hart_csr h)) in
  let src := scalar_status_operand h immediate operand in
  scalar_status_modify_csr h supervisor operand immediate clear = Some cs' ->
  csr_mstatus cs' =
    if bool_decide (bv_unsigned operand = 0) then csr_mstatus (hart_csr h)
    else scalar_machine_status_written_value supervisor (csr_mstatus (hart_csr h))
      (scalar_cause_modify_value old src clear).
Proof.
  cbn zeta. unfold scalar_status_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - destruct supervisor; intro Hwrite; inversion Hwrite; reflexivity.
Qed.

Theorem scalar_status_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate clear cs' :
  let addr := scalar_machine_status_addr supervisor in
  let old := scalar_machine_status_read_value supervisor (csr_mstatus (hart_csr h)) in
  let writeback := scalar_status_csrrw_old h supervisor rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_status_modify_csr h supervisor operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_status_modify_source_insn supervisor operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_status_csrrw_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_status_modify_csr_frame _ _ _ _ _ _ Hwrite)) as Hcount.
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
    (ins := scalar_status_modify_source_insn supervisor operand rd immediate clear)
    (rd := rd) (src_v := scalar_status_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_status_modify_source_insn, scalar_status_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; destruct supervisor; reflexivity.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_status_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.

Theorem scalar_doCSR_status_modify_runs fallback s supervisor rd src clear (zero : bool) :
  let addr := scalar_machine_status_addr supervisor in
  let old := ST.register_lookup mstatus_reg s in
  let rdv := scalar_machine_status_read_value supervisor old in
  let op := scalar_cause_modify_op clear in
  let selected := scalar_machine_status_written_value supervisor old (scalar_cause_modify_value rdv src clear) in
  let changed := if zero then s else ST.register_set mstatus_reg selected s in
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  mstatus_sync_sd old = old ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd rdv) tr.
Proof.
  intros addr old rdv op selected changed Hmisa Hpriv Hfixed Hmpp Hsd.
  assert (H344 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct supervisor; reflexivity).
  assert (H144 : @eq_vec 12 addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct supervisor; reflexivity).
  pose proof (ScalarAccessMachineStatusWriteBody.sail_machine_status_access_run
    fallback s supervisor) as Haccess.
  assert (Hcheck : forall access : ST.CSRAccessType,
    exists tr, sail_run (with_registers fallback) (Sail.check_CSR_result addr ST.Machine access)
      s (ST.CSR_Check_OK tt) s tr) by (intro access; exact (Haccess access Hmisa)).
  pose proof (ScalarAccessMachineStatusWriteBody.sail_machine_status_read_run
    fallback s supervisor Hpriv Hfixed Hsd) as Hread.
  assert (Hwrite : forall v : word64,
    exists f tr, sail_run (with_registers fallback)
      (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
      (ST.register_set mstatus_reg (scalar_machine_status_written_value supervisor old v) s) tr).
  { intro v. destruct (sail_configured_machine_status_write_raw
      fallback s supervisor v Hmisa Hpriv Hfixed Hmpp) as (tr & Hr).
    eexists _, tr. exact Hr. }
  destruct clear.
  - pose proof (doCSR_csrrc_factored_machine addr ST.mstatus
      (scalar_machine_status_written_value supervisor) fallback s rd src zero old rdv
      Hpriv H344 H144 Hcheck Hread Hwrite) as Hrun.
    destruct zero; exact Hrun.
  - pose proof (doCSR_csrrs_factored_machine addr ST.mstatus
      (scalar_machine_status_written_value supervisor) fallback s rd src zero old rdv
      Hpriv H344 H144 Hcheck Hread Hwrite) as Hrun.
    destruct zero; exact Hrun.
Qed.
Theorem scalar_sail_status_modify_hart_body board mem h s supervisor (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_machine_status_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_status_csrrw_old h supervisor rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else ST.register_set mstatus_reg (csr_mstatus cs') s in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  hart_mstatus_configured_write_profile h ->
  scalar_status_modify_csr h supervisor operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero changed body instruction Hrel Hmachine Hmisa Hprofile Hwrite.
  destruct Hprofile as (Hfixed & [_ Hmpp] & Hsd).
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hisa : ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa).
  { rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)). exact Hmisa. }
  assert (Hold : ST.register_lookup mstatus_reg s = csr_mstatus (hart_csr h))
    by exact (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
  assert (Hfixed_raw : mstatus_configured_fixed_fields (ST.register_lookup mstatus_reg s))
    by now rewrite Hold.
  assert (Hmpp_raw : bv_unsigned (bv_extract 11 2 (ST.register_lookup mstatus_reg s)) <> 2)
    by now rewrite Hold.
  assert (Hsd_raw : mstatus_sync_sd (ST.register_lookup mstatus_reg s) = ST.register_lookup mstatus_reg s)
    by now rewrite Hold.
  set (old := scalar_machine_status_read_value supervisor (csr_mstatus (hart_csr h))).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_status_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_status_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_status_modify_selected _ _ _ _ _ _ Hwrite) as Hselected.
  change (csr_mstatus cs' =
    if zero then csr_mstatus (hart_csr h)
    else scalar_machine_status_written_value supervisor (csr_mstatus (hart_csr h))
      (scalar_cause_modify_value old (scalar_status_operand h immediate operand) clear))
    in Hselected.
  destruct (scalar_doCSR_status_modify_runs reject_effects s supervisor rd src clear zero
    Hisa Hpriv Hfixed_raw Hmpp_raw Hsd_raw) as (tdo & Hdo).
  set (raw_status := ST.register_lookup mstatus_reg s).
  set (generated_old := scalar_machine_status_read_value supervisor raw_status).
  assert (Hbody : sail_xwrite
    (if zero then s else ST.register_set mstatus_reg
      (scalar_machine_status_written_value supervisor raw_status
        (scalar_cause_modify_value generated_old src clear)) s)
    rd generated_old = body).
  { unfold body, changed, generated_old, raw_status. rewrite Hsrc, Hselected, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else ST.register_set mstatus_reg
      (scalar_machine_status_written_value supervisor raw_status
        (scalar_cause_modify_value generated_old src clear)) s)
      rd generated_old) tdo) in Hdo.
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
      unfold scalar_status_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * exact (ScalarAccessMachineStatusWriteHart.scalar_status_set_hart_frame _ _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.
