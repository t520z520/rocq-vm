(** * Machine supervisor environment configuration CSRRW and CSRRWI. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_SupervisorVecSatp PrivEquiv_MretSret CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv
  FloatEquiv_Freg SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  SatpModePreservation Sv39EquivPmpScan MisaPreservation ScalarAccessMscratchWriteback
  IrqEquivSelect IrqEquivMtiComposition BoardTrapVectorModes TrapEquivProjection.

From RocqVMProofs.SailEquiv Require Import ScalarAccessSenvcfgWriteMask
  ScalarAccessSenvcfgWriteExact ScalarAccessMachineSenvcfgRead.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_senvcfg_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_senvcfg_source_insn operand rd immediate : Instr :=
  let addr := sup_senvcfg_addr in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Theorem scalar_source_senvcfg_write_value cs cs' value :
  csr_write cs PrivM sup_senvcfg_addr value = Some cs' ->
  csr_senvcfg cs' = bv_and value senvcfg_writable_mask.
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_senvcfg_csr_frame cs cs' value :
  csr_write cs PrivM sup_senvcfg_addr value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_read_senvcfg_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime sup_senvcfg_addr = Some (csr_senvcfg cs).
Proof. reflexivity. Qed.

Definition scalar_csrrw_senvcfg_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else csr_senvcfg (hart_csr h).

Local Lemma scalar_senvcfg_lookup_xreg_other r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) sup_senvcfg_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  cbn [sup_senvcfg_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_senvcfg_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM sup_senvcfg_addr v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set sup_senvcfg_reg (csr_senvcfg cs') s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (ST.register_set sup_senvcfg_reg (csr_senvcfg cs') s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_senvcfg_lookup_xreg_other with (r := r).
    exact Hx. }
  inversion Hwrite; subst cs'; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other;
    [apply Hfr|apply register_bitvector_64_beq_false; pose proof (sail_freg_num_range r);
      cbn [sup_senvcfg_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_csrrw_senvcfg_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd (immediate : bool) cs' :
  let addr := sup_senvcfg_addr in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_senvcfg_operand h immediate operand in
  let source_insn := scalar_senvcfg_source_insn operand rd immediate in
  let old := scalar_csrrw_senvcfg_old h rd in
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
  { pose proof (scalar_senvcfg_csr_frame _ _ _ Hwrite) as Hcount.
    unfold retire_csr_to, retire_to, bump_counters, h_write.
    rewrite MisaPreservation.write_xreg_preserves_csr.
    cbn [set_csr hart_csr]. rewrite <- Hcount.
    unfold addr. reflexivity. }
  assert (Hlatch : csr_latch_stip_on_stce_disable addr mtime (hart_csr h) cs' = cs').
  { unfold addr. reflexivity. }
  rewrite <- Hretire. unfold h_write. rewrite <- Hlatch.
  eapply StepUsing_CSR with (op := CsrRW) (ins := source_insn)
    (rd := rd) (src_v := src) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - destruct immediate; [right | left]; exists operand; repeat split.
  - unfold old, scalar_csrrw_senvcfg_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_senvcfg_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma scalar_senvcfg_addr_not_mip :
  @eq_vec 12 sup_senvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Local Lemma scalar_senvcfg_addr_not_sip :
  @eq_vec 12 sup_senvcfg_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Local Lemma scalar_senvcfg_write_runs fallback s v :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s) ->
  exists f tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_senvcfg_addr v) s (@Values.Ok word64 unit f)
    (ST.register_set sup_senvcfg_reg (bv_and v senvcfg_writable_mask) s) tr.
Proof.
  intros Hpriv Hguard.
  exists (bv_and v senvcfg_writable_mask).
  exact (sail_write_senvcfg_fiom_exact fallback s v Hpriv Hguard).
Qed.

Local Lemma scalar_senvcfg_write_guard_implies_sse_clear s :
  senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s) ->
  bv_bit (scalar_senvcfg_lookup s) 3 = false.
Proof.
  intro Hguard. change (senvcfg_fiom_only (scalar_senvcfg_lookup s)) in Hguard.
  destruct Hguard as [-> | ->]; reflexivity.
Qed.

Local Lemma scalar_senvcfg_check_machine_runs fallback s
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) access :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_senvcfg_addr ST.Machine access) s (ST.CSR_Check_OK tt) s tr.
Proof.
  assert (Hpriv : Sail.check_CSR_priv sup_senvcfg_addr ST.Machine = ST.returnM true)
    by (vm_compute; reflexivity).
  assert (Haccess : Sail.check_CSR_access sup_senvcfg_addr access = true)
    by (destruct access; vm_compute; reflexivity).
  assert (Hdefined : Sail.is_CSR_accessible sup_senvcfg_addr ST.Machine access =
    ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_S) (ST.returnM true))
    by (destruct access; reflexivity).
  assert (Hstate : Sail.stateen_allows_CSR_access sup_senvcfg_addr ST.Machine access =
    ST.returnM true)
    by (destruct access; vm_compute; reflexivity).
  assert (Hret : exists tr, sail_run (with_registers fallback) (ST.returnM true) s true s tr).
  { exists []. exact (@SailRunRet _ (with_registers fallback) bool true s). }
  assert (Hcheck : exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR sup_senvcfg_addr ST.Machine access) s true s tr).
  { unfold Sail.check_CSR. rewrite Hpriv, Haccess, Hdefined, Hstate.
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [exact Hret |].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [exact Hret |].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; [|exact Hret].
    apply ScalarAccessMachineSenvcfgRead.senvcfg_and_true_runs; assumption. }
  destruct Hcheck as [tr Hrun].
  unfold Sail.check_CSR_result. exists (tr ++ [])%list.
  eapply sail_run_bind; [exact Hrun | constructor].
Qed.

Theorem scalar_doCSR_senvcfg_csrrw_runs fallback s rd src src_zero :
  let old := ST.register_lookup sup_senvcfg_reg s in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR sup_senvcfg_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (ST.register_set sup_senvcfg_reg (bv_and src senvcfg_writable_mask) s) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv Hguard HS.
  destruct (doCSR_sup_csrrw_machine sup_senvcfg_addr ST.senvcfg
    (fun _ value => bv_and value senvcfg_writable_mask) fallback s rd src src_zero
    (ST.register_lookup sup_senvcfg_reg s) Hpriv
    scalar_senvcfg_addr_not_mip scalar_senvcfg_addr_not_sip
    (scalar_senvcfg_check_machine_runs fallback s HS)
    (sail_read_senvcfg_machine_exact fallback s Hpriv
      (scalar_senvcfg_write_guard_implies_sse_clear s Hguard))
    (fun v => scalar_senvcfg_write_runs fallback s v Hpriv Hguard)) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_senvcfg_csrrw_body board mem h s (operand rd : reg_id) (immediate : bool) cs' :
  let addr := sup_senvcfg_addr in
  let old := scalar_csrrw_senvcfg_old h rd in
  let changed := ST.register_set sup_senvcfg_reg (csr_senvcfg cs') s in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_senvcfg_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  senvcfg_fiom_only (csr_senvcfg (hart_csr h)) ->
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
  pose proof (R_hart_senvcfg h s Hrel) as Hold.
  change (ST.register_lookup sup_senvcfg_reg s = csr_senvcfg (hart_csr h)) in Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hinput : value = src).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hvalue : csr_senvcfg cs' = bv_and src senvcfg_writable_mask).
  { now rewrite (scalar_source_senvcfg_write_value _ _ _ Hwrite), Hinput. }
  assert (Hguard' : senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s)) by now rewrite Hold.
  destruct (scalar_doCSR_senvcfg_csrrw_runs reject_effects s rd src src_zero Hpriv Hguard' HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (ST.register_set sup_senvcfg_reg (bv_and src senvcfg_writable_mask) s) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else ST.register_lookup sup_senvcfg_reg s) = body).
  { unfold body, changed, old, scalar_csrrw_senvcfg_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (ST.register_set sup_senvcfg_reg (bv_and src senvcfg_writable_mask) s) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else ST.register_lookup sup_senvcfg_reg s)) tdo) in Hdo.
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
    + apply R_hart_write_xreg. now apply scalar_senvcfg_set_hart_frame with (v := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      rewrite register_lookup_set_other by (reflexivity). reflexivity.
Qed.
