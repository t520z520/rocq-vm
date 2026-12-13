(** * Configured misa CSR operations in machine mode. *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch
  CsrEquiv_Mstatus CsrEquiv_MisaConfigured ScalarAccessMachineMisaRead
  ScalarAccessMscratchWriteback FenceEquiv HartStateEquiv MachineRegisterEquiv PCBridge ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition.

Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition machine_misa_source_op op : CsrOp :=
  match op with ST.CSRRW => CsrRW | ST.CSRRS => CsrRS | ST.CSRRC => CsrRC end.

Definition machine_misa_source_insn operand rd immediate op : Instr :=
  let source_op := machine_misa_source_op op in
  if immediate : bool then I_CSRImm source_op rd operand scalar_misa_addr
  else I_CSRReg source_op rd operand scalar_misa_addr.

Definition machine_misa_insn operand rd immediate op :=
  sail_csr_decoded scalar_misa_addr operand rd immediate op.

Definition machine_misa_word operand rd immediate op :=
  encode_csr_raw scalar_misa_addr operand rd immediate op.

Definition machine_misa_do_write (operand : reg_id) (op : ST.csrop) :=
  match op with
  | ST.CSRRW => true
  | _ => negb (bool_decide (bv_unsigned operand = 0))
  end.

Definition machine_misa_source_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else csr_misa (hart_csr h).

Definition machine_misa_sail_updated s op zero :=
  if match op with ST.CSRRW => true | _ => negb zero end
  then ST.register_set configured_misa_register (scalar_misa_lookup s) s
  else s.

Local Lemma misa_register_set_current_frame s q :
  ST.register_lookup q (ST.register_set configured_misa_register (scalar_misa_lookup s) s) =
  ST.register_lookup q s.
Proof.
  unfold scalar_misa_lookup, configured_misa_register, ST.register_set.
  destruct s. destruct q; try reflexivity.
  match goal with r : ST.register_bitvector_64 |- _ => destruct r; reflexivity end.
Qed.

Local Lemma machine_misa_check_any_runs fallback s access :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result scalar_misa_addr ST.Machine access) s (ST.CSR_Check_OK tt) s tr.
Proof.
  apply check_CSR_result_trap_always_ok_runs.
  destruct access; vm_compute; reflexivity.
Qed.

Local Lemma machine_misa_write_runs fallback s value :
  scalar_misa_lookup s = rva20s64_misa ->
  exists result tr, sail_run (with_registers fallback) (Sail.write_CSR scalar_misa_addr value)
    s (@Values.Ok word64 unit result)
    (ST.register_set configured_misa_register (scalar_misa_lookup s) s) tr.
Proof.
  intro Hmisa.
  exists rva20s64_misa. rewrite Hmisa.
  exact (sail_write_misa_keeps_configured_value fallback s value Hmisa).
Qed.

Local Lemma machine_misa_xwrite_zero s rd a b :
  Instances.generic_eq (ST.Regidx rd) Sail.zreg = true ->
  sail_xwrite s rd a = sail_xwrite s rd b.
Proof.
  rewrite ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero.
  intro H. apply bool_decide_eq_true in H. apply sail_xreg_none in H.
  unfold sail_xwrite. now rewrite H.
Qed.

Theorem sail_doCSR_machine_misa_runs fallback s rd op src zero :
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_misa_lookup s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_misa_addr src (ST.Regidx rd) op (Sail.csr_access_type op rd_zero zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (machine_misa_sail_updated s op zero) rd (scalar_misa_lookup s)) tr.
Proof.
  cbn zeta. intros Hpriv Hmisa.
  pose proof (machine_misa_check_any_runs fallback s) as Hcheck.
  pose proof (ScalarAccessMachineMisaRead.scalar_misa_read_runs fallback s) as Hread.
  pose proof (fun value => machine_misa_write_runs fallback s value Hmisa) as Hwrite.
  pose proof ScalarAccessMachineMisaRead.machine_misa_addr_not_mip as H344.
  pose proof ScalarAccessMachineMisaRead.machine_misa_addr_not_sip as H144.
  destruct op.
  - destruct (doCSR_csrrw_factored_machine scalar_misa_addr ST.misa (fun old _ => old)
      fallback s rd src zero (scalar_misa_lookup s) (scalar_misa_lookup s)
      Hpriv H344 H144 Hcheck Hread Hwrite) as (tr & Hrun).
    cbn beta in Hrun.
    destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hrd.
    + rewrite (machine_misa_xwrite_zero (ST.register_set configured_misa_register (scalar_misa_lookup s) s) rd _ (scalar_misa_lookup s) Hrd) in Hrun.
      exact (ex_intro _ tr Hrun).
    + exact (ex_intro _ tr Hrun).
  - destruct (doCSR_csrrs_factored_machine scalar_misa_addr ST.misa (fun old _ => old)
      fallback s rd src zero (scalar_misa_lookup s) (scalar_misa_lookup s)
      Hpriv H344 H144 Hcheck Hread Hwrite) as (tr & Hrun).
    destruct zero.
    + exact (ex_intro _ tr Hrun).
    + exact (ex_intro _ tr Hrun).
  - destruct (doCSR_csrrc_factored_machine scalar_misa_addr ST.misa (fun old _ => old)
      fallback s rd src zero (scalar_misa_lookup s) (scalar_misa_lookup s)
      Hpriv H344 H144 Hcheck Hread Hwrite) as (tr & Hrun).
    destruct zero.
    + exact (ex_intro _ tr Hrun).
    + exact (ex_intro _ tr Hrun).
Qed.

Theorem sail_execute_machine_misa fallback s operand rd immediate op :
  let zero := bool_decide (bv_unsigned operand = 0) in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_misa_lookup s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (machine_misa_insn operand rd immediate op)) s Sail.RETIRE_SUCCESS
    (sail_xwrite (machine_misa_sail_updated s op zero) rd (scalar_misa_lookup s)) tr.
Proof.
  intros zero Hpriv Hmisa. unfold machine_misa_insn.
  destruct immediate.
  - destruct (sail_doCSR_machine_misa_runs fallback s rd op
       (@Sail.zero_extend' 5 64 operand) (@eq_vec 5 operand (Sail.zeros' 5)) Hpriv Hmisa)
      as (tr & Hrun).
    assert (Htest : @eq_vec 5 operand (Sail.zeros' 5) = zero).
    { unfold zero. apply Bool.eq_true_iff_eq.
      rewrite eq_vec_true_iff, bool_decide_eq_true. split.
      - intros ->. reflexivity.
      - intro H. apply bv_eq. exact H. }
    rewrite Htest in Hrun.
    apply (execute_csr_imm_from_doCSR fallback s scalar_misa_addr operand rd op _ tr).
    now rewrite Htest.
  - destruct (sail_doCSR_machine_misa_runs fallback s rd op (sail_xread s operand)
       (Instances.generic_eq (ST.Regidx operand) Sail.zreg) Hpriv Hmisa)
      as (tr & Hrun).
    assert (Htest : Instances.generic_eq (ST.Regidx operand) Sail.zreg = zero)
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero operand).
    rewrite Htest in Hrun.
    apply (execute_csr_reg_from_doCSR fallback s scalar_misa_addr operand rd op _ tr).
    now rewrite Htest.
Qed.

Theorem machine_misa_source_retires {Float : FloatOps} cfg irqs mtime h txns raw tlb ic
    operand rd immediate op :
  let source_insn := machine_misa_source_insn operand rd immediate op in
  let value := csr_misa (hart_csr h) in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros source_insn value Hpriv Hwait Hnone Hfetch.
  set (old := match op with
    | ST.CSRRW => if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0 else value
    | _ => value
    end).
  set (writing := match op with
    | ST.CSRRW => true | _ => negb (bool_decide (bv_unsigned operand = 0))
    end).
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) scalar_misa_addr writing
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd old)
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg, old, writing.
       destruct op, (bool_decide (bv_unsigned rd = 0)), (bool_decide (bv_unsigned operand = 0)); reflexivity. }
  assert (Hlatch : (if writing then csr_latch_stip_on_stce_disable scalar_misa_addr mtime (hart_csr h) (hart_csr h)
    else hart_csr h) = hart_csr h) by (destruct writing; reflexivity).
  replace (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) with
    (set_csr (set_icache (set_tlb h tlb) ic)
      (if writing then csr_latch_stip_on_stce_disable scalar_misa_addr mtime (hart_csr h) (hart_csr h)
       else hart_csr h)) by now rewrite Hlatch.
  eapply StepUsing_CSR with
    (op := machine_misa_source_op op) (ins := source_insn) (rd := rd)
    (src_v := if immediate then zext64 operand else read_xreg h operand)
    (do_write := writing) (old_v := old) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold source_insn, machine_misa_source_insn, writing.
    destruct immediate; [right | left]; exists operand; destruct op; repeat split.
  - unfold machine_misa_source_op, old.
    destruct op, (bool_decide (bv_unsigned rd = 0)); rewrite ?Hpriv; reflexivity.
  - unfold writing, machine_misa_source_op.
    destruct op, (bool_decide (bv_unsigned operand = 0)); cbn [negb]; rewrite ?Hpriv; reflexivity.
Qed.

Theorem scalar_sail_misa_csr_body board mem h s operand rd immediate op :
  let writing := machine_misa_do_write operand op in
  let old := machine_misa_source_old h rd in
  let changed := if writing then
    ST.register_set configured_misa_register (csr_misa (hart_csr h)) s else s in
  let body := sail_xwrite changed rd old in
  R_hart h s -> hart_priv h = PrivM ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  (exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (machine_misa_insn operand rd immediate op)) (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg h rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros writing old changed body Hrel Hmachine Hmisa_source.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { now rewrite (R_hart_privilege _ _ Hrel), Hmachine. }
  assert (Hrelated : scalar_misa_lookup s = csr_misa (hart_csr h)).
  { exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)). }
  assert (Hchanged :
    machine_misa_sail_updated s op (bool_decide (bv_unsigned operand = 0)) = changed).
  { unfold machine_misa_sail_updated, changed, writing, machine_misa_do_write.
    now rewrite Hrelated. }
  assert (Hresult : sail_xwrite changed rd (scalar_misa_lookup s) = body).
  { unfold body, old, machine_misa_source_old. rewrite Hrelated.
    destruct (bool_decide (bv_unsigned rd = 0)) eqn:Hrd; [|reflexivity].
    apply bool_decide_eq_true in Hrd. apply sail_xreg_none in Hrd.
    unfold sail_xwrite. now rewrite Hrd. }
  destruct (sail_execute_machine_misa reject_effects s operand rd immediate op Hpriv
    (eq_trans Hrelated Hmisa_source)) as (tr & Hrun).
  rewrite Hchanged, Hresult in Hrun.
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - assert (Hframe : forall q, ST.register_lookup q changed = ST.register_lookup q s).
    { intro q. unfold changed. destruct writing; [|reflexivity].
      rewrite <- Hrelated. apply misa_register_set_current_frame. }
    split.
    + unfold body. apply R_hart_write_xreg.
      eapply R_hart_frame_tlb; [exact Hrel | intros q _; exact (Hframe q)].
    + unfold body. rewrite xwrite_preserves_sail_nextpc.
      exact (Hframe sail_nextpc_reg).
Qed.
