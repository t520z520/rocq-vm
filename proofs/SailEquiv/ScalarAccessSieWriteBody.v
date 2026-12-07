(** * Supervisor interrupt enable in machine mode CSRRW and CSRRWI. *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessMieGeneralMask ScalarAccessMieReachable
  ScalarAccessMieWriteBody ScalarAccessSieRead ScalarAccessMachineSieRead ScalarAccessSieWrite
  CsrEquiv_SupervisorVecSatp.

From RocqVMProofs.SailEquiv Require Import CsrEquiv_Mstatus.

Import ListNotations.
Open Scope Z_scope.

Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition scalar_sie_source_insn operand rd immediate : Instr :=
  if immediate : bool then I_CSRImm CsrRW rd operand scalar_sie_addr
  else I_CSRReg CsrRW rd operand scalar_sie_addr.

Definition scalar_csrrw_sie_old h (rd : reg_id) : word64 :=
  if bool_decide (bv_unsigned rd = 0) then Z_to_bv 64 0
  else get_sie (hart_csr h).

Local Lemma scalar_sie_csr_frame cs cs' value :
  csr_write cs PrivM scalar_sie_addr value = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Lemma scalar_source_read_sie_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime scalar_sie_addr = Some (get_sie cs).
Proof. reflexivity. Qed.

Theorem scalar_source_sie_write_value cs cs' value :
  csr_write cs PrivM scalar_sie_addr value = Some cs' ->
  csr_mie cs' = bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs)).
Proof. intros Hwrite; inversion Hwrite; reflexivity. Qed.

Local Definition replace_mie cs value :=
  mkCsrState (csr_misa cs) (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) value
    (csr_mip_sw cs) (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
    (csr_mcycle cs) (csr_minstret cs) (csr_pmp cs).

Local Lemma mie_mask_id value :
  mie_write_old_supported value -> bv_and value mie_mask = value.
Proof.
  intro Hsupported. apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_and_64 by exact Hj.
  destruct (bv_bit mie_mask j) eqn:Hmask; [apply Bool.andb_true_r |].
  now rewrite (Hsupported j Hmask).
Qed.

Local Lemma sie_write_factor_through_mie cs cs' value :
  mie_write_old_supported (csr_mie cs) ->
  csr_write cs PrivM scalar_sie_addr value = Some cs' ->
  csr_write cs PrivM trap_mie_addr (csr_mie cs') = Some cs'.
Proof.
  intros Hsupported Hwrite.
  pose proof (csr_write_preserves_mie_support _ _ _ _ _ Hwrite Hsupported) as Hpost.
  pose proof (mie_mask_id _ Hpost) as Hmask.
  change (Some (replace_mie cs (bv_masked_write (csr_mie cs) value
    (bv_and mie_mask (csr_mideleg cs)))) = Some cs') in Hwrite.
  injection Hwrite as <-.
  change (Some (replace_mie cs
    (bv_and (bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs))) mie_mask)) =
    Some (replace_mie cs (bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs))))).
  change (bv_and (bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs))) mie_mask =
    bv_masked_write (csr_mie cs) value (bv_and mie_mask (csr_mideleg cs))) in Hmask.
  now rewrite Hmask.
Qed.

Definition scalar_sie_written s value :=
  bv_masked_write (ST.register_lookup trap_mie_reg s) value
    (bv_and mie_mask (ST.register_lookup trap_mideleg_reg s)).

Local Lemma scalar_sie_csr_check_runs fallback s access :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result scalar_sie_addr ST.Machine access) s (ST.CSR_Check_OK tt) s tr.
Proof.
  intro HS. eapply check_CSR_sup_machine_runs; [|exact HS].
  destruct access; vm_compute; reflexivity.
Qed.

Local Lemma scalar_sie_write_runs fallback s v :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mie_write_old_supported (ST.register_lookup trap_mie_reg s) ->
  exists f tr, sail_run (with_registers fallback)
    (Sail.write_CSR scalar_sie_addr v) s (@Values.Ok word64 unit f)
    (ST.register_set trap_mie_reg (scalar_sie_written s v) s) tr.
Proof.
  intros Hpriv Hsupported.
  exists (Sail.lower_mie (scalar_sie_written s v) (ST.register_lookup trap_mideleg_reg s)).
  exact (sail_write_sie_machine fallback s v Hpriv Hsupported).
Qed.

Theorem scalar_csrrw_sie_source_retires `{FloatOps}
    cfg irqs mtime h txns raw tlb ic operand rd (immediate : bool) cs' :
  let addr := scalar_sie_addr in
  let h_read := set_icache (set_tlb h tlb) ic in
  let src := scalar_mie_operand h immediate operand in
  let source_insn := scalar_sie_source_insn operand rd immediate in
  let old := scalar_csrrw_sie_old h rd in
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
  { pose proof (scalar_sie_csr_frame _ _ _ Hwrite) as Hcount.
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
  - unfold old, scalar_csrrw_sie_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply scalar_source_read_sie_machine.
  - now rewrite Hpriv.
Qed.


Local Lemma scalar_sie_addr_not_mip :
  @eq_vec 12 scalar_sie_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Local Lemma scalar_sie_addr_not_sip :
  @eq_vec 12 scalar_sie_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute; reflexivity. Qed.

Theorem scalar_doCSR_sie_csrrw_runs fallback s rd src src_zero :
  let old := scalar_sie_lookup s in
  let rd_zero := Instances.generic_eq (ST.Regidx rd) Sail.zreg in
  let wb := if rd_zero then Sail.zeros' 64 else old in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mie_write_old_supported (ST.register_lookup trap_mie_reg s) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR scalar_sie_addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW rd_zero src_zero))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite (ST.register_set trap_mie_reg (scalar_sie_written s src) s) rd wb) tr.
Proof.
  cbn zeta. intros Hpriv Hold HS.
  destruct (doCSR_csrrw_factored_machine scalar_sie_addr ST.mie
    (fun _ value => scalar_sie_written s value) fallback s rd src src_zero
    (ST.register_lookup trap_mie_reg s) (scalar_sie_lookup s) Hpriv
    scalar_sie_addr_not_mip scalar_sie_addr_not_sip
    (fun access => scalar_sie_csr_check_runs fallback s access HS)
    (sail_read_sie_machine fallback s Hpriv Hold)
    (fun v => scalar_sie_write_runs fallback s v Hpriv Hold)) as [tr Hrun].
  exists tr. destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg); exact Hrun.
Qed.

Theorem scalar_sail_sie_csrrw_body board mem h s (operand rd : reg_id) (immediate : bool) cs' :
  let addr := scalar_sie_addr in
  let old := scalar_csrrw_sie_old h rd in
  let changed := ST.register_set trap_mie_reg (csr_mie cs') s in
  let body := sail_xwrite changed rd old in
  let instruction := CsrEquiv_DecodeMscratch.sail_csr_decoded addr operand rd immediate ST.CSRRW in
  let value := scalar_mie_operand h immediate operand in
  R_hart h s -> hart_priv h = PrivM ->
  mie_write_old_supported (csr_mie (hart_csr h)) ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  csr_write (hart_csr h) PrivM addr value = Some cs' ->
  (exists trace, sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
    (s, mem) Sail.RETIRE_SUCCESS (body, mem) trace) /\
  R_hart (write_xreg (set_csr h cs') rd old) body /\ sail_nextpc body = sail_nextpc s.
Proof.
  intros addr old changed body instruction value Hrel Hmachine Hsupported HS Hwrite.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  pose proof (R_hart_machine_csrs _ _ Hrel) as Hmc.
  pose proof (R_mc_mie _ _ Hmc) as Hmie.
  pose proof (R_mc_mideleg _ _ Hmc) as Hmideleg.
  change (ST.register_lookup trap_mie_reg s = csr_mie (hart_csr h)) in Hmie.
  change (ST.register_lookup trap_mideleg_reg s = csr_mideleg (hart_csr h)) in Hmideleg.
  assert (Hold : scalar_sie_lookup s = get_sie (hart_csr h)).
  { unfold scalar_sie_lookup, get_sie. now rewrite Hmie, Hmideleg. }
  set (src := if immediate then @Sail.zero_extend' 5 64 operand else sail_xread s operand).
  set (src_zero := if immediate then @eq_vec 5 operand (Sail.zeros' 5)
    else Instances.generic_eq (ST.Regidx operand) Sail.zreg).
  assert (Hinput : value = src).
  { destruct immediate; [reflexivity | exact (R_hart_xregs _ _ Hrel operand)]. }
  assert (Hvalue : csr_mie cs' = scalar_sie_written s src).
  { unfold scalar_sie_written.
    now rewrite (scalar_source_sie_write_value _ _ _ Hwrite), Hinput, Hmie, Hmideleg. }
  assert (Hsupported_generated : mie_write_old_supported (ST.register_lookup trap_mie_reg s))
    by now rewrite Hmie.
  destruct (scalar_doCSR_sie_csrrw_runs reject_effects s rd src src_zero Hpriv Hsupported_generated HS)
    as (tdo & Hdo).
  assert (Hbody : sail_xwrite (ST.register_set trap_mie_reg (scalar_sie_written s src) s) rd
    (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
     else scalar_sie_lookup s) = body).
  { unfold body, changed, old, scalar_csrrw_sie_old.
    assert (Hrd : Instances.generic_eq (ST.Regidx rd) Sail.zreg = bool_decide (bv_unsigned rd = 0))
      by exact (ScalarAccessMscratchWriteback.scalar_mscratch_rd_zero rd).
    rewrite Hrd, <- Hvalue, Hold.
    assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hzero. }
  change (sail_run (with_registers reject_effects)
    (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
      (Sail.csr_access_type ST.CSRRW (Instances.generic_eq (ST.Regidx rd) Sail.zreg) src_zero))
    s Sail.RETIRE_SUCCESS (sail_xwrite (ST.register_set trap_mie_reg (scalar_sie_written s src) s) rd
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg then Sail.zeros' 64
       else scalar_sie_lookup s)) tdo) in Hdo.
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
    + apply R_hart_write_xreg.
      eapply ScalarAccessMieWriteBody.scalar_mie_set_hart_frame; [exact Hrel|].
      exact (sie_write_factor_through_mie _ _ value Hsupported Hwrite).
    + rewrite xwrite_preserves_sail_nextpc. unfold sail_nextpc.
      rewrite register_lookup_set_other by (reflexivity). reflexivity.
Qed.
