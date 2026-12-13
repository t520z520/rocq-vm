(** * Machine mcounteren and scounteren CSR set and clear *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_PlainRw
  CsrEquiv_DecodeMscratch ScalarAccessCauseModify ScalarAccessCauseModifySource ScalarAccessMscratchWriteback
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition MisaPreservation
  ScalarAccessMachineCounterenRead ScalarAccessCounterenWriteExact ScalarAccessCounterenWriteBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_counteren_modify_source_insn supervisor operand rd immediate clear : Instr :=
  let addr := machine_counteren_read_addr supervisor in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_counteren_modify_csr h supervisor operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (machine_counteren_read_addr supervisor)
    (scalar_cause_modify_value (machine_counteren_value supervisor (hart_csr h))
      (scalar_counteren_operand h immediate operand) clear).

Lemma scalar_counteren_modify_csr_available h supervisor operand immediate clear :
  exists cs', scalar_counteren_modify_csr h supervisor operand immediate clear = Some cs'.
Proof.
  unfold scalar_counteren_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - apply scalar_counteren_write_csr_available.
Qed.

Lemma scalar_counteren_modify_csr_frame h supervisor operand immediate clear cs' :
  scalar_counteren_modify_csr h supervisor operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_counteren_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - destruct supervisor; intro Hwrite; inversion Hwrite; repeat split.
Qed.

Lemma scalar_counteren_modify_selected h supervisor operand immediate clear cs' :
  let old := machine_counteren_value supervisor (hart_csr h) in
  let src := scalar_counteren_operand h immediate operand in
  scalar_counteren_modify_csr h supervisor operand immediate clear = Some cs' ->
  scalar_counteren_selected supervisor cs' =
    if bool_decide (bv_unsigned operand = 0) then scalar_counteren_selected supervisor (hart_csr h)
    else scalar_counteren_write_value (scalar_cause_modify_value old src clear).
Proof.
  cbn zeta. unfold scalar_counteren_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - apply scalar_source_counteren_write_agrees.
Qed.

Theorem scalar_counteren_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd immediate clear cs' :
  let addr := machine_counteren_read_addr supervisor in
  let old := machine_counteren_value supervisor (hart_csr h) in
  let writeback := scalar_csrrw_counteren_old h supervisor rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_counteren_modify_csr h supervisor operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_counteren_modify_source_insn supervisor operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_csrrw_counteren_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  set (do_write := negb (bool_decide (bv_unsigned operand = 0))).
  assert (Hretire : retire_csr_to (hart_csr h) addr do_write h_write next = retire_to h_write next).
  { pose proof (proj1 (scalar_counteren_modify_csr_frame _ _ _ _ _ _ Hwrite)) as Hcount.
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
    (ins := scalar_counteren_modify_source_insn supervisor operand rd immediate clear)
    (rd := rd) (src_v := scalar_counteren_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_counteren_modify_source_insn, scalar_counteren_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; apply ScalarAccessCounterenWriteBody.scalar_read_counteren_machine.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_counteren_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.
Theorem scalar_doCSR_counteren_modify_runs fallback s supervisor rd src clear (zero : bool) :
  let addr := machine_counteren_read_addr supervisor in
  let old := machine_counteren_lookup s supervisor in
  let op := scalar_cause_modify_op clear in
  let selected := scalar_counteren_write_value (scalar_cause_modify_value old src clear) in
  let changed := if zero then s else ST.register_set (machine_counteren_read_reg supervisor) selected s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr.
Proof.
  intros addr old op selected changed Hpriv HS.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (ScalarAccessMachineCounterenRead.machine_counteren_read_runs fallback s supervisor) as (tr & Hr).
  destruct (sail_wX_bits_runs fallback changed rd old) as (tx & Hx).
  pose proof (ScalarAccessMachineCounterenRead.machine_counteren_addr_not_mip supervisor) as H344.
  pose proof (ScalarAccessMachineCounterenRead.machine_counteren_addr_not_sip supervisor) as H144.
  fold addr in H344, H144, Hr. fold old in Hr.
  destruct zero.
  - assert (Haccess : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true =
      ST.CSRRead) by (destruct clear; reflexivity).
    destruct (ScalarAccessCounterenWriteBody.machine_counteren_check_access_runs
      fallback s supervisor ST.CSRRead HS) as (tc & Hc).
    fold addr in Hc. rewrite Haccess.
    exists (tp ++ tc ++ tp ++ tr ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx | constructor].
  - assert (Haccess : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
      ST.CSRReadWrite) by (destruct clear; reflexivity).
    destruct (ScalarAccessCounterenWriteBody.machine_counteren_check_access_runs
      fallback s supervisor ST.CSRReadWrite HS) as (tc & Hc).
    destruct (sail_write_counteren_exact fallback s supervisor (scalar_cause_modify_value old src clear))
      as (tw & Hw).
    fold addr in Hc, Hw. rewrite Haccess.
    exists (tp ++ tc ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    destruct clear.
    all: eapply sail_run_bind; [exact Hw |].
    all: cbn beta iota zeta; eapply sail_run_bind; [exact Hx | constructor].
Qed.

Theorem scalar_sail_counteren_modify_body board mem h s supervisor (operand rd : reg_id) immediate clear cs' :
  let addr := machine_counteren_read_addr supervisor in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_csrrw_counteren_old h supervisor rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs') s in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  scalar_counteren_modify_csr h supervisor operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero changed body instruction Hrel Hmachine HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : machine_counteren_lookup s supervisor = machine_counteren_value supervisor (hart_csr h)).
  { destruct supervisor.
    - change (zext64 (ST.register_lookup (ST.R_bitvector_32 ST.scounteren) s) =
        zext64 (csr_scounteren (hart_csr h))).
      rewrite (R_hart_scounteren h s Hrel). reflexivity.
    - change (zext64 (ST.register_lookup (ST.R_bitvector_32 ST.mcounteren) s) =
        zext64 (csr_mcounteren (hart_csr h))).
      rewrite (R_hart_mcounteren h s Hrel). reflexivity. }
  set (old := machine_counteren_value supervisor (hart_csr h)).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_counteren_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_csrrw_counteren_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_counteren_modify_selected _ _ _ _ _ _ Hwrite) as Hselected.
  change (scalar_counteren_selected supervisor cs' =
    if zero then scalar_counteren_selected supervisor (hart_csr h)
    else scalar_counteren_write_value (scalar_cause_modify_value old (scalar_counteren_operand h immediate operand) clear))
    in Hselected.
  destruct (scalar_doCSR_counteren_modify_runs reject_effects s supervisor rd src clear zero Hpriv HS)
    as (tdo & Hdo).
  set (generated_old := machine_counteren_lookup s supervisor).
  assert (Hbody : sail_xwrite
    (if zero then s else ST.register_set (machine_counteren_read_reg supervisor)
      (scalar_counteren_write_value (scalar_cause_modify_value generated_old src clear)) s)
    rd generated_old = body).
  { unfold body, changed, generated_old. rewrite Hsrc, Hselected, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else ST.register_set (machine_counteren_read_reg supervisor)
      (scalar_counteren_write_value (scalar_cause_modify_value generated_old src clear)) s)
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
      unfold scalar_counteren_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * exact (ScalarAccessCounterenWriteBody.scalar_counteren_set_hart_frame _ _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.
