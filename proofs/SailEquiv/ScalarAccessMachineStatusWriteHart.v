(** * Paired hart instruction bodies for configured machine status CSRRW/I *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  XRegBridge PCBridge ClockBridge FenceEquiv MachineRegisterEquiv CsrExecCore
  CsrEquiv_Mstatus CsrEquiv_PlainRw CsrEquiv_DecodeMscratch ScalarAccessLoadState
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  MisaPreservation ScalarAccessMscratchWriteback BoardMstatusWriteProfile
  BoardMstatusSdPreservation ScalarMstatusModePreservation ScalarAccessMachineStatusWriteBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_status_operand h (immediate : bool) operand :=
  if immediate then zext64 operand else read_xreg h operand.

Definition scalar_status_csrrw_source_insn supervisor operand rd (immediate : bool) : Instr :=
  let addr := scalar_machine_status_addr supervisor in
  if immediate then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Definition scalar_status_csrrw_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else scalar_machine_status_read_value supervisor (csr_mstatus (hart_csr h)).

Local Lemma scalar_status_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (scalar_machine_status_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof. destruct supervisor; intro Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_status_lookup_xreg_other r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) mstatus_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  cbn [mstatus_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_status_set_hart_frame h s supervisor v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (scalar_machine_status_addr supervisor) v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set mstatus_reg (csr_mstatus cs') s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (ST.register_set mstatus_reg (csr_mstatus cs') s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_status_lookup_xreg_other with (r := r).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hsc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [mstatus_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_status_csrrw_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd (immediate : bool) cs' :
  let addr := scalar_machine_status_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_status_operand h immediate operand in
  let source_insn := scalar_status_csrrw_source_insn supervisor operand rd immediate in
  let old := scalar_status_csrrw_old h supervisor rd in
  let h_write := write_xreg (set_csr h_read cs') rd old in
  let next := bv_add_Z (hart_pc h) 4 in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM addr src = Some cs' ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to h_write next).
Proof.
  intros addr h_read src source_insn old h_write next Hpriv Hwait Hnone Hwrite Hfetch.
  assert (Hretire : retire_csr_to (hart_csr h) addr true h_write next = retire_to h_write next).
  { pose proof (scalar_status_csr_frame _ _ _ _ Hwrite) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. destruct supervisor; reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. destruct supervisor; reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_status_csrrw_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. destruct supervisor; reflexivity.
  - now rewrite Hpriv.
Qed.


Theorem scalar_sail_status_csrrw_hart_body board mem h s supervisor
    (operand rd : reg_id) (immediate : bool) cs' :
  let addr := scalar_machine_status_addr supervisor in
  let value := scalar_status_operand h immediate operand in
  let old := scalar_status_csrrw_old h supervisor rd in
  let insn := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let body := sail_xwrite (ST.register_set mstatus_reg (csr_mstatus cs') s) rd old in
  R_hart h s -> hart_priv h = PrivM ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  hart_mstatus_configured_write_profile h ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.execute insn)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) tr) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr value old insn body Hrel Hmachine Hmisa Hprofile Hwrite.
  destruct Hprofile as (Hfixed & [_ Hmpp] & Hsd).
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hisa : ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa).
  { rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)). exact Hmisa. }
  assert (Hold : ST.register_lookup mstatus_reg s = csr_mstatus (hart_csr h))
    by exact (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
  set (raw_src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  assert (Hsrc : value = raw_src).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hstored : scalar_machine_status_written_value supervisor (csr_mstatus (hart_csr h)) value =
    csr_mstatus cs').
  { destruct supervisor; inversion Hwrite; reflexivity. }
  assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
    by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
  assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  assert (Hfixed_raw : mstatus_configured_fixed_fields (ST.register_lookup mstatus_reg s))
    by now rewrite Hold.
  assert (Hmpp_raw : bv_unsigned (bv_extract 11 2 (ST.register_lookup mstatus_reg s)) <> 2)
    by now rewrite Hold.
  assert (Hsd_raw : mstatus_sync_sd (ST.register_lookup mstatus_reg s) = ST.register_lookup mstatus_reg s)
    by now rewrite Hold.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute insn)
    s Sail.RETIRE_SUCCESS body tr).
  { pose proof (sail_configured_machine_status_csrrw reject_effects s supervisor operand rd immediate
        Hisa Hpriv Hfixed_raw Hmpp_raw Hsd_raw) as Hrun.
    change (exists tr, sail_run (with_registers reject_effects) (Sail.execute insn) s Sail.RETIRE_SUCCESS
      (sail_xwrite (ST.register_set mstatus_reg
        (scalar_machine_status_written_value supervisor (ST.register_lookup mstatus_reg s) raw_src) s)
        rd (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
          else scalar_machine_status_read_value supervisor (ST.register_lookup mstatus_reg s))) tr) in Hrun.
    now rewrite Hold, <- Hsrc, Hstored, Hrd, Hzero in Hrun. }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body. split.
    + apply R_hart_write_xreg. exact (scalar_status_set_hart_frame h s supervisor value cs' Hrel Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. reflexivity.
Qed.
