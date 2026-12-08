(** * Paired hart instruction bodies for machine mcycle and minstret CSRRS/CSRRC *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_SupervisorVecSatp CounterCsrWrite CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback ScalarAccessMachineCounterRead ScalarAccessMachineCounterWriteBody
  ScalarAccessMachineStatusWriteHart ScalarAccessCauseModify ScalarAccessCauseModifySource
  ScalarAccessCounterWriteRetiredState TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_machine_counter_modify_source_insn instret operand rd immediate clear : Instr :=
  let addr := scalar_machine_counter_addr instret in
  let op := scalar_cause_modify_source_op clear in
  if immediate : bool then I_CSRImm op rd operand addr else I_CSRReg op rd operand addr.

Definition scalar_machine_counter_modify_csr h instret operand immediate clear : option CsrState :=
  if bool_decide (bv_unsigned operand = 0) then Some (hart_csr h)
  else csr_write (hart_csr h) PrivM (scalar_machine_counter_addr instret)
    (scalar_cause_modify_value (scalar_machine_counter_value instret (hart_csr h))
      (scalar_status_operand h immediate operand) clear).

Lemma scalar_machine_counter_modify_csr_available h instret operand immediate clear :
  exists cs', scalar_machine_counter_modify_csr h instret operand immediate clear = Some cs'.
Proof.
  unfold scalar_machine_counter_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - exists (hart_csr h). reflexivity.
  - destruct instret; eexists; reflexivity.
Qed.

Lemma scalar_machine_counter_modify_csr_frame h instret operand immediate clear cs' :
  scalar_machine_counter_modify_csr h instret operand immediate clear = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h) /\
  csr_mip_sw cs' = csr_mip_sw (hart_csr h) /\ sstc_enabled cs' = sstc_enabled (hart_csr h).
Proof.
  unfold scalar_machine_counter_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. repeat split.
  - destruct instret; intro Hwrite; inversion Hwrite; repeat split.
Qed.

Lemma scalar_machine_counter_modify_selected h instret operand immediate clear cs' :
  let old := scalar_machine_counter_value instret (hart_csr h) in
  let src := scalar_status_operand h immediate operand in
  scalar_machine_counter_modify_csr h instret operand immediate clear = Some cs' ->
  scalar_machine_counter_value instret cs' =
    if bool_decide (bv_unsigned operand = 0) then scalar_machine_counter_value instret (hart_csr h)
    else scalar_cause_modify_value old src clear.
Proof.
  cbn zeta. unfold scalar_machine_counter_modify_csr.
  destruct (bool_decide (bv_unsigned operand = 0)).
  - intro H. inversion H. reflexivity.
  - destruct instret; intro Hwrite; inversion Hwrite; reflexivity.
Qed.

Theorem scalar_machine_counter_modify_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic instret operand rd immediate clear cs' :
  let addr := scalar_machine_counter_addr instret in
  let old := scalar_machine_counter_value instret (hart_csr h) in
  let writeback := scalar_machine_counter_csrrw_old h instret rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let next := bv_add_Z (hart_pc h) 4 in
  let do_write := negb (bool_decide (bv_unsigned operand = 0)) in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_machine_counter_modify_csr h instret operand immediate clear = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw
    (Some (scalar_machine_counter_modify_source_insn instret operand rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_csr_to (hart_csr h) addr do_write
      (write_xreg (set_csr h_read cs') rd writeback) next).
Proof.
  intros addr old writeback h_read next do_write Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hmask : write_xreg (set_csr h_read cs') rd writeback = write_xreg (set_csr h_read cs') rd old).
  { unfold writeback, scalar_machine_counter_csrrw_old, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  rewrite Hmask.
  set (h_write := write_xreg (set_csr h_read cs') rd old).
  assert (Hlatch : (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') = cs').
  { unfold addr. destruct do_write, instret; reflexivity. }
  unfold h_write.
  replace cs' with (if do_write then csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs'
    else cs') at 1 by exact Hlatch.
  eapply StepUsing_CSR with (op := scalar_cause_modify_source_op clear)
    (ins := scalar_machine_counter_modify_source_insn instret operand rd immediate clear)
    (rd := rd) (src_v := scalar_status_operand h immediate operand) (do_write := do_write)
    (old_v := old) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_machine_counter_modify_source_insn, scalar_status_operand, scalar_cause_modify_source_op.
    destruct immediate, clear; [right | right | left | left]; exists operand; repeat split.
  - unfold scalar_cause_modify_source_op, old.
    destruct clear; rewrite Hpriv; destruct instret; reflexivity.
  - unfold do_write, scalar_cause_modify_source_op.
    unfold scalar_machine_counter_modify_csr, scalar_cause_modify_value in Hwrite.
    destruct (bool_decide (bv_unsigned operand = 0)); destruct clear;
      cbn [negb] in *; try (inversion Hwrite; reflexivity); now rewrite Hpriv.
Qed.


Theorem scalar_doCSR_machine_counter_modify_runs fallback s instret rd src clear (zero : bool) :
  let addr := scalar_machine_counter_addr instret in
  let old := scalar_machine_counter_lookup instret s in
  let op := scalar_cause_modify_op clear in
  let value := scalar_cause_modify_value old src clear in
  let changed := if zero then s else scalar_machine_counter_write_state instret s value in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd old) tr.
Proof.
  intros addr old op value changed Hpriv.
  destruct zero.
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true =
      ST.CSRRead) by (destruct clear; reflexivity).
    rewrite Hacc.
    exact (ScalarAccessMachineCounterRead.machine_counter_doCSR_read_runs fallback s instret rd op src Hpriv).
  - assert (Hacc : Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
      ST.CSRReadWrite) by (destruct clear; reflexivity).
    assert (Hcheck : Sail.check_CSR_result addr ST.Machine ST.CSRReadWrite =
      ST.returnM (ST.CSR_Check_OK tt)) by (destruct instret; vm_compute; reflexivity).
    assert (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
      by (destruct instret; reflexivity).
    assert (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
      by (destruct instret; reflexivity).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
    destruct (sail_read_machine_counter_exact fallback s instret) as (tr & Hr).
    destruct (sail_write_machine_counter_exact fallback s instret value) as (tw & Hw).
    destruct (sail_wX_bits_runs fallback changed rd old) as (tx & Hx).
    rewrite Hacc.
    exists (tp ++ tp ++ tr ++ tw ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, Hcheck, bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m.
    cbn beta iota zeta. destruct clear.
    all: eapply sail_run_bind; [exact Hw |].
    all: cbn beta iota zeta; eapply sail_run_bind; [exact Hx | constructor].
Qed.


Theorem scalar_sail_machine_counter_modify_hart_body board mem h s instret (operand rd : reg_id) immediate clear cs' :
  let addr := scalar_machine_counter_addr instret in
  let op := scalar_cause_modify_op clear in
  let writeback := scalar_machine_counter_csrrw_old h instret rd in
  let zero := bool_decide (bv_unsigned operand = 0) in
  let changed := if zero then s else scalar_machine_counter_write_state instret s (scalar_machine_counter_value instret cs') in
  let body := sail_xwrite changed rd writeback in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate op in
  R_hart h s -> hart_priv h = PrivM ->
  scalar_machine_counter_modify_csr h instret operand immediate clear = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd writeback) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr op writeback zero changed body instruction Hrel Hmachine Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hold : scalar_machine_counter_lookup instret s = scalar_machine_counter_value instret (hart_csr h)).
  { apply scalar_machine_counter_related. exact (R_hart_counters _ _ Hrel). }
  set (old := scalar_machine_counter_value instret (hart_csr h)).
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : src = scalar_status_operand h immediate operand).
  { destruct immediate; [reflexivity | symmetry; exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hwb : forall st, sail_xwrite st rd old = sail_xwrite st rd writeback).
  { intro st. unfold writeback, scalar_machine_counter_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hzero; [|reflexivity].
    apply bool_decide_eq_true in Hzero. apply sail_xreg_none in Hzero.
    unfold sail_xwrite. now rewrite Hzero. }
  pose proof (scalar_machine_counter_modify_selected _ _ _ _ _ _ Hwrite) as Hselected.
  change (scalar_machine_counter_value instret cs' =
    if zero then scalar_machine_counter_value instret (hart_csr h)
    else scalar_cause_modify_value old (scalar_status_operand h immediate operand) clear)
    in Hselected.
  destruct (scalar_doCSR_machine_counter_modify_runs reject_effects s instret rd src clear zero
    Hpriv) as (tdo & Hdo).
  set (generated_old := scalar_machine_counter_lookup instret s).
  assert (Hbody : sail_xwrite
    (if zero then s else scalar_machine_counter_write_state instret s
      (scalar_cause_modify_value generated_old src clear))
    rd generated_old = body).
  { unfold body, changed, generated_old. rewrite Hsrc, Hselected, Hold.
    destruct zero; apply Hwb. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (if zero then s else scalar_machine_counter_write_state instret s
      (scalar_cause_modify_value generated_old src clear))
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
      unfold scalar_machine_counter_modify_csr in Hwrite. fold zero in Hwrite.
      destruct zero.
      * inversion Hwrite; subst cs'. replace (set_csr h (hart_csr h)) with h by (destruct h; reflexivity).
        exact Hrel.
      * rewrite Hselected.
        exact (ScalarAccessMachineCounterWriteBody.scalar_machine_counter_set_hart_frame _ _ _ _ _ Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. destruct zero; [reflexivity|].
      unfold sail_nextpc, scalar_machine_counter_write_state.
      destruct instret; unfold write_minstret_state;
        repeat rewrite register_lookup_set_other by reflexivity; reflexivity.
Qed.

Theorem scalar_machine_counter_modify_latch instret (zero : bool) s rd (v old : word64) :
  ST.register_lookup sail_minstret_increment_reg
    (sail_xwrite (if zero then s else scalar_machine_counter_write_state instret s v) rd old) =
  if instret && negb zero then false else ST.register_lookup sail_minstret_increment_reg s.
Proof.
  destruct zero, instret; cbn [negb andb].
  - apply sail_xwrite_lookup_other_bucket. intros; discriminate.
  - apply sail_xwrite_lookup_other_bucket. intros; discriminate.
  - apply (scalar_machine_counter_write_latch true).
  - apply (scalar_machine_counter_write_latch false).
Qed.

Theorem scalar_machine_counter_modify_clock_gate instret (zero : bool) s rd (v old : word64) :
  let body := sail_xwrite (if zero then s else scalar_machine_counter_write_state instret s v) rd old in
  clock_gate body (ST.register_lookup sail_priv_reg body) =
  clock_gate s (ST.register_lookup sail_priv_reg s).
Proof.
  intros body. unfold body. destruct zero.
  - unfold clock_gate. fold sail_mcountinhibit_reg.
    rewrite (sail_xwrite_lookup_other_number s rd old ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket s rd old sail_priv_reg) by (intros; discriminate).
    rewrite (sail_xwrite_lookup_other_bucket s rd old sail_mcountinhibit_reg) by (intros; discriminate).
    reflexivity.
  - apply scalar_machine_counter_write_clock_gate.
Qed.


Corollary scalar_machine_counter_modify_retire_hart_agrees instret (zero : bool) old_cs h s_body :
  R_hart h s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    (if instret && negb zero then false else negb (bv_bit (csr_mcountinhibit old_cs) 2)) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  R_hart (retire_csr_to old_cs (scalar_machine_counter_addr instret) (negb zero)
      h (sail_nextpc s_body))
    (tick_clock_state (successful_try_step_state s_body)).
Proof.
  intros Hbody Hcycle Hir Htrigger.
  pose proof (scalar_retire_with_sampled_ir_hart_agrees h s_body _ Hbody Hcycle Hir Htrigger) as Hfinal.
  destruct instret, zero; exact Hfinal.
Qed.

