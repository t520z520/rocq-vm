(** * Machine address translation and protection CSRRW and CSRRWI. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessSatpWriteMask.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_satp_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_satp_source_insn operand rd immediate : Instr :=
  let addr := sup_satp_addr in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Theorem scalar_source_satp_write_value cs cs' value :
  csr_write cs PrivM sup_satp_addr value = Some cs' ->
  csr_satp cs' = legalize_satp (csr_satp cs) value.
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_satp_csr_frame cs cs' value :
  csr_write cs PrivM sup_satp_addr value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_read_satp_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime sup_satp_addr = Some (csr_satp cs).
Proof. reflexivity. Qed.

Definition scalar_csrrw_satp_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else csr_satp (hart_csr h).

Local Lemma scalar_satp_lookup_xreg_other r x :
  sail_xreg r = Some x ->
  ST.register_beq (ST.R_bitvector_64 x) sup_satp_reg = false.
Proof.
  intro Hx. apply register_bitvector_64_beq_false.
  pose proof (sail_xreg_ordinal_range r x Hx).
  cbn [sup_satp_reg ST.num_of_register_bitvector_64]; lia.
Qed.

Local Lemma scalar_satp_set_hart_frame h s v cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM sup_satp_addr v = Some cs' ->
  R_hart (set_csr h cs') (ST.register_set sup_satp_reg (csr_satp cs') s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs') (ST.register_set sup_satp_reg (csr_satp cs') s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by now apply scalar_satp_lookup_xreg_other with (r := r).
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
      cbn [sup_satp_reg ST.num_of_register_bitvector_64]; lia]].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_csrrw_satp_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd (immediate : bool) cs' :
  let addr := sup_satp_addr in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_satp_operand h immediate operand in
  let source_insn := scalar_satp_source_insn operand rd immediate in
  let old := scalar_csrrw_satp_old h rd in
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
  { pose proof (scalar_satp_csr_frame _ _ _ Hwrite) as Hcount.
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
  - unfold old, scalar_csrrw_satp_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_satp_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma scalar_satp_addr_not_mip :
  @eq_vec 12 sup_satp_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Local Lemma scalar_satp_addr_not_sip :
  @eq_vec 12 sup_satp_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Local Lemma scalar_satp_write_runs fallback s v :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists f tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_satp_addr v) s (@Values.Ok word64 unit f)
    (ST.register_set sup_satp_reg (legalize_satp (ST.register_lookup sup_satp_reg s) v) s) tr.
Proof.
  intros Hpriv Hsxl HS.
  eexists. eapply sail_write_satp_exact.
  - exact Hpriv.
  - now apply sail_supervisor_architecture_rv64_runs.
  - now apply sail_legalize_satp_configured_agrees.
Qed.

Local Lemma scalar_satp_check_machine_ok access :
  Sail.check_CSR_result sup_satp_addr ST.Machine access =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. destruct access; vm_compute; reflexivity. Qed.

Local Lemma scalar_satp_check_machine_runs fallback s access :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result sup_satp_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  exact (check_CSR_result_trap_always_ok_runs fallback s sup_satp_addr access
    (scalar_satp_check_machine_ok access)).
Qed.

Theorem scalar_doCSR_satp_csrrw_runs fallback s rd src src_zero :
  let old := ST.register_lookup sup_satp_reg s in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR sup_satp_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (ST.register_set sup_satp_reg (legalize_satp (ST.register_lookup sup_satp_reg s) src) s) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv Hsxl HS.
  destruct (doCSR_sup_csrrw_machine sup_satp_addr ST.satp
    legalize_satp fallback s rd src src_zero
    (ST.register_lookup sup_satp_reg s) Hpriv
    scalar_satp_addr_not_mip scalar_satp_addr_not_sip
    (scalar_satp_check_machine_runs fallback s)
    (sail_read_satp_exact fallback s Hpriv)
    (fun v => scalar_satp_write_runs fallback s v Hpriv Hsxl HS)) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_satp_csrrw_body board mem h s (operand rd : reg_id) (immediate : bool) cs' :
  let addr := sup_satp_addr in
  let old := scalar_csrrw_satp_old h rd in
  let changed := ST.register_set sup_satp_reg (csr_satp cs') s in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_satp_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine Hsxl HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (R_hart_satp h s Hrel) as Hold.
  change (ST.register_lookup sup_satp_reg s = csr_satp (hart_csr h)) in Hold.
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hinput : value = src).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hvalue : csr_satp cs' = legalize_satp (ST.register_lookup sup_satp_reg s) src).
  { now rewrite (scalar_source_satp_write_value _ _ _ Hwrite), Hinput, Hold. }
  destruct (scalar_doCSR_satp_csrrw_runs reject_effects s rd src src_zero Hpriv Hsxl HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (ST.register_set sup_satp_reg (legalize_satp (ST.register_lookup sup_satp_reg s) src) s) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else ST.register_lookup sup_satp_reg s) = body).
  { unfold body, changed, old, scalar_csrrw_satp_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (ST.register_set sup_satp_reg (legalize_satp (ST.register_lookup sup_satp_reg s) src) s) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else ST.register_lookup sup_satp_reg s)) tdo) in Hdo.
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
    + apply R_hart_write_xreg. now apply scalar_satp_set_hart_frame with (v := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      rewrite register_lookup_set_other by (reflexivity). reflexivity.
Qed.
