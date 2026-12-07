(** * Machine CSRRW and CSRRWI on mcounteren and scounteren *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_PlainRw
  CsrEquiv_DecodeMscratch MachineRegisterEquiv FloatEquiv_Freg
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition MisaPreservation
  ScalarAccessMscratchWriteback ScalarAccessMachineCounterenRead ScalarAccessCounterenWriteExact.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_counteren_operand h immediate operand :=
  if immediate : bool then zext64 operand else read_xreg h operand.

Definition scalar_counteren_source_insn supervisor operand rd immediate : Instr :=
  let addr := machine_counteren_read_addr supervisor in
  if immediate : bool then I_CSRImm CsrRW rd operand addr else I_CSRReg CsrRW rd operand addr.

Definition scalar_csrrw_counteren_old h supervisor (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else machine_counteren_value supervisor (hart_csr h).

Local Lemma scalar_read_counteren_machine cfg cs irqs mtime supervisor :
  csr_read cfg cs PrivM irqs mtime (machine_counteren_read_addr supervisor) =
    Some (machine_counteren_value supervisor cs).
Proof. destruct supervisor; reflexivity. Qed.

Local Lemma scalar_counteren_csr_frame cs cs' supervisor value :
  csr_write cs PrivM (machine_counteren_read_addr supervisor) value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; reflexivity. Qed.

Theorem scalar_counteren_set_hart_frame h s supervisor value cs' :
  R_hart h s ->
  csr_write (hart_csr h) PrivM (machine_counteren_read_addr supervisor) value = Some cs' ->
  R_hart (set_csr h cs')
    (ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs') s).
Proof.
  intros Hrel Hwrite.
  destruct Hrel as [Hpc Hx Hpriv Hmc Hsc Hextra Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  assert (Hx' : R_xregs (set_csr h cs')
    (ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs') s)).
  { intro r. specialize (Hx r).
    unfold sail_xread in *.
    destruct (sail_xreg r) as [x|] eqn:Hr; [|exact Hx].
    rewrite register_lookup_set_other by (destruct supervisor; reflexivity).
    exact Hx. }
  destruct supervisor; inversion Hwrite; subst cs'; constructor.
  all: try solve [exact Hx'].
  all: try solve [unfold R_pc, sail_pc in *; rewrite register_lookup_set_other by reflexivity; exact Hpc].
  all: try solve [unfold R_privilege in *; rewrite register_lookup_set_other by reflexivity; exact Hpriv].
  all: try solve [destruct Hmc; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [destruct Hsc; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hextra; constructor;
    first [rewrite register_lookup_set_same; reflexivity | rewrite register_lookup_set_other by reflexivity; assumption]].
  all: try solve [destruct Hcnt; constructor; rewrite register_lookup_set_other by reflexivity; assumption].
  all: try solve [unfold R_counter_inhibit in *; rewrite register_lookup_set_other by reflexivity; exact Hci].
  all: try solve [intro r; unfold sail_fread; rewrite register_lookup_set_other by reflexivity; apply Hfr].
  all: try solve [unfold R_fcsr in *; rewrite register_lookup_set_other by reflexivity; exact Hfcsr].
  all: try solve [destruct Hpmp as [Hcfg Haddr]; constructor; intro i;
    [unfold sail_pmpcfg_at | unfold sail_pmpaddr_at]; rewrite register_lookup_set_other by reflexivity;
    [exact (Hcfg i) | exact (Haddr i)]].
  all: try solve [unfold R_wait, sail_hart_state in *; rewrite register_lookup_set_other by reflexivity; exact Hwait].
  all: destruct Hb; constructor; try rewrite register_lookup_set_other by reflexivity; assumption.
Qed.

Theorem scalar_csrrw_counteren_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic supervisor operand rd (immediate : bool) cs' :
  let addr := machine_counteren_read_addr supervisor in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_counteren_operand h immediate operand in
  let source_insn := scalar_counteren_source_insn supervisor operand rd immediate in
  let old := scalar_csrrw_counteren_old h supervisor rd in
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
  { pose proof (scalar_counteren_csr_frame _ _ _ _ Hwrite) as Hcount.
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
  - unfold old, scalar_csrrw_counteren_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_read_counteren_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma machine_counteren_check_access_runs fallback s supervisor access :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (machine_counteren_read_addr supervisor) ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  intros (te & Henabled).
  assert (Hcheck : Sail.check_CSR (machine_counteren_read_addr supervisor) ST.Machine access =
    ST.Defs.bind (Sail.currentlyEnabled (machine_counteren_extension supervisor))
      (fun enabled => if enabled then ST.returnM true else ST.returnM false)).
  { destruct supervisor, access; vm_compute; reflexivity. }
  eexists. unfold Sail.check_CSR_result. rewrite Hcheck.
  eapply sail_run_bind;
    [eapply sail_run_bind; [exact Henabled | cbn beta iota zeta; constructor] |
     cbn beta iota zeta; constructor].
Qed.

Theorem scalar_doCSR_counteren_csrrw_runs fallback s supervisor rd src src_zero :
  let addr := machine_counteren_read_addr supervisor in
  let old := machine_counteren_lookup s supervisor in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  let changed := ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_write_value src) s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite changed rd wb) tr.
Proof.
  intros addr old rd_zero wb changed Hpriv HS.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (ScalarAccessMachineCounterenRead.machine_counteren_read_runs fallback s supervisor) as (tr & Hr).
  destruct (sail_write_counteren_exact fallback s supervisor src) as (tw & Hw).
  destruct (sail_wX_bits_runs fallback changed rd wb) as (tx & Hx).
  pose proof (ScalarAccessMachineCounterenRead.machine_counteren_addr_not_mip supervisor) as H344.
  pose proof (ScalarAccessMachineCounterenRead.machine_counteren_addr_not_sip supervisor) as H144.
  fold addr in H344, H144, Hw, Hr.
  fold old in Hr. fold changed in Hw.
  unfold wb in *.
  destruct rd_zero.
  - destruct (machine_counteren_check_access_runs fallback s supervisor ST.CSRWrite HS) as (tc & Hc).
    fold addr in Hc.
    cbn [Sail.csr_access_type].
    exists (tp ++ tc ++ tp ++ tw ++ tx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
    cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta. rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx | constructor].
  - destruct (machine_counteren_check_access_runs fallback s supervisor ST.CSRReadWrite HS) as (tc & Hc).
    fold addr in Hc.
    cbn [Sail.csr_access_type].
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
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta. eapply sail_run_bind; [exact Hx | constructor].
Qed.

Theorem scalar_sail_counteren_csrrw_body board mem h s supervisor (operand rd : reg_id) (immediate : bool) cs' :
  let addr := machine_counteren_read_addr supervisor in
  let old := scalar_csrrw_counteren_old h supervisor rd in
  let changed := ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs') s in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_counteren_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled (machine_counteren_extension supervisor)) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine HS Hwrite.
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
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hinput : value = src).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hvalue : scalar_counteren_selected supervisor cs' = scalar_counteren_write_value src).
  { now rewrite (scalar_source_counteren_write_agrees _ _ _ _ Hwrite), Hinput. }
  destruct (scalar_doCSR_counteren_csrrw_runs reject_effects s supervisor rd src src_zero Hpriv HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_write_value src) s) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else machine_counteren_lookup s supervisor) = body).
  { unfold body, changed, old, scalar_csrrw_counteren_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_write_value src) s) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else machine_counteren_lookup s supervisor)) tdo) in Hdo.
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
    + apply R_hart_write_xreg. now apply scalar_counteren_set_hart_frame with (value := value).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      rewrite register_lookup_set_other by (destruct supervisor; reflexivity). reflexivity.
Qed.
