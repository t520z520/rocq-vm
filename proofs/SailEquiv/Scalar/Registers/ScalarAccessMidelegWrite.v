(** * Guarded machine CSRRW and CSRRWI on mideleg *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SepcScause PrivEquiv_MretSret CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv
  FloatEquiv_Freg SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  SatpModePreservation Sv39EquivPmpScan MisaPreservation ScalarAccessMscratchWriteback ScalarAccessMidelegGeneralMask.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_mideleg_lookup s := ST.register_lookup trap_mideleg_reg s.
Definition scalar_mideleg_set s v := ST.register_set trap_mideleg_reg v s.

Definition scalar_mideleg_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_mideleg_source_insn operand rd immediate : Instr :=
  let addr := trap_mideleg_addr in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Theorem scalar_source_mideleg_write_value cs cs' value :
  csr_write cs PrivM (trap_mideleg_addr) value = Some cs' ->
  csr_mideleg cs' = bv_and value (Z_to_bv 64 0x2222).
Proof.  intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_mideleg_csr_frame cs cs' value :
  csr_write cs PrivM (trap_mideleg_addr) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs /\
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof.  intros Hwrite; inversion Hwrite; repeat split. Qed.

Local Lemma scalar_read_mideleg_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime (trap_mideleg_addr) =
  Some (csr_mideleg cs).
Proof.  vm_compute; reflexivity. Qed.

Definition scalar_csrrw_mideleg_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else csr_mideleg (hart_csr h).

Local Lemma scalar_mideleg_lookup_xreg_other r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) trap_mideleg_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
   cbn [trap_mideleg_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_mideleg_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (trap_mideleg_addr) v = Some cs' ->
  R_hart (set_csr h cs') (scalar_mideleg_set s (csr_mideleg cs')).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (scalar_mideleg_set s (csr_mideleg cs'))).
  { intro r. specialize (Hx r).
    unfold sail_xread, scalar_mideleg_set in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_mideleg_lookup_xreg_other with (r := r).
    exact Hx. }
  inversion Hwrite; subst cs'; constructor.
  all: unfold scalar_mideleg_set; cbn [trap_mideleg_reg].
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_csrrw_mideleg_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd (immediate : bool) cs' :
  let addr := trap_mideleg_addr in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_mideleg_operand h immediate operand in
  let source_insn := scalar_mideleg_source_insn operand rd immediate in
  let old := scalar_csrrw_mideleg_old h rd in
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
  { pose proof (proj1 (scalar_mideleg_csr_frame _ _ _ Hwrite)) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr.  reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr.  reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_csrrw_mideleg_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_mideleg_machine.
  - now rewrite Hpriv.
Qed.


Theorem scalar_doCSR_mideleg_csrrw_runs fallback s rd src src_zero :
  let old := scalar_mideleg_lookup s in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR trap_mideleg_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_mideleg_set s (bv_and src (Z_to_bv 64 0x222))) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv HS.
  assert (Hw : forall v, exists f tr,
    sail_run (with_registers fallback) (Sail.write_CSR trap_mideleg_addr v) s
      (@Values.Ok word64 unit f)
      (scalar_mideleg_set s (bv_and v (Z_to_bv 64 0x222))) tr).
  { intro v. destruct (sail_write_mideleg_result_masked_0x222 fallback s v HS) as [tr Hrun].
    exists (bv_and v (Z_to_bv 64 0x222)), tr. exact Hrun. }
  destruct (doCSR_trap_csrrw_machine trap_mideleg_addr ST.mideleg
    (fun _ v => bv_and v (Z_to_bv 64 0x222)) fallback s rd src src_zero
    (scalar_mideleg_lookup s) Hpriv ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) (fun access => check_CSR_mideleg_machine_runs fallback s access HS)
    (sail_read_mideleg_exact fallback s) Hw) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_mideleg_csrrw_body board mem h s (operand rd : reg_id) (immediate : bool) cs' :
  let addr := trap_mideleg_addr in
  let old := scalar_csrrw_mideleg_old h rd in
  let changed := scalar_mideleg_set s (csr_mideleg cs') in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_mideleg_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  bv_bit value 13 = false ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine Hguard HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (R_mc_mideleg _ _ (R_hart_machine_csrs _ _ Hrel)) as Hold.
  change (scalar_mideleg_lookup s = csr_mideleg (hart_csr h)) in Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hvalue : csr_mideleg cs' = bv_and src (Z_to_bv 64 0x222)).
  { rewrite (scalar_source_mideleg_write_value _ _ _ Hwrite).
    rewrite (proj2 (mideleg_masks_agree_iff_overflow_clear value) Hguard).
    assert (Hv : value = src).
    { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
    now rewrite Hv. }
  destruct (scalar_doCSR_mideleg_csrrw_runs reject_effects s rd src src_zero Hpriv HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (scalar_mideleg_set s (bv_and src (Z_to_bv 64 0x222))) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else scalar_mideleg_lookup s) = body).
  { unfold body, changed, old, scalar_csrrw_mideleg_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (scalar_mideleg_set s (bv_and src (Z_to_bv 64 0x222))) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else scalar_mideleg_lookup s)) tdo) in Hdo.
  rewrite Hbody in Hdo.
  assert (Hrun : exists tr, sail_run (with_registers reject_effects) (Sail.execute instruction)
    s Sail.RETIRE_SUCCESS body tr).
  { destruct immediate.
    - exact (execute_csr_imm_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo Hdo).
    - exact (execute_csr_reg_from_doCSR reject_effects s addr operand rd ST.CSRRW body tdo Hdo). }
  destruct Hrun as [tr Hrun].
  split.
  - exists tr. now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - unfold body, changed. split.
    + apply R_hart_write_xreg. now apply scalar_mideleg_set_hart_frame with (v := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc, scalar_mideleg_set.
      rewrite register_lookup_set_other by ( reflexivity). reflexivity.
Qed.
