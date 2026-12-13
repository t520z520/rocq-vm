(** * Full architectural state at a delegated interrupt trap *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge XRegBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv EcallEbreakEquiv IrqEquivTrapBoundary
  IrqEquivMtiFullState WfiEquiv_EntryMacro ScalarAccessSupervisorTrap ScalarAccessSupervisorInterruptRun TrapEquivSupervisor IrqEquivSelect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Ltac scalar_supervisor_distinct_from_ordinal Hrange :=
  let E := fresh "E" in
  let Hreg := fresh "Hreg" in
  intro E; first [discriminate E |
    injection E as Hreg;
    apply (f_equal ST.num_of_register_bitvector_64) in Hreg;
    cbn [ST.num_of_register_bitvector_64] in Hreg;
    lia].

Theorem scalar_supervisor_interrupt_related_from_fields h s s_handler irq :
  let code := interrupt_code irq in
  let body := trap_body_hart h true code (Z_to_bv 64 0) in
  R_hart h s ->
  hart_priv h <> PrivM ->
  bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code) = true ->
  s_handler = supervisor_interrupt_store_state s (hart_priv h) (sail_pc s)
    (Sail.interruptType_bits_forwards (sail_interrupt_of irq)) ->
  R_privilege body s_handler ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_handler = csr_mstatus (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s_handler = csr_scause (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s_handler = csr_sepc (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s_handler = csr_stval (hart_csr body) ->
  R_hart body (put_sail_pc s_handler (hart_pc body)).
Proof.
  intros code body Hrel Hnotm Hdeleg Hhandler Hpriv Hstatus Hcause Hepc Hval.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  set (s_pc := put_sail_pc s_handler (hart_pc body)).
  assert (Hframe : forall r : ST.register,
    r <> ST.R_bitvector_64 ST.scause ->
    r <> ST.R_bitvector_64 ST.mstatus ->
    r <> ST.R_bitvector_64 ST.hstatus ->
    r <> ST.R_bitvector_64 ST.stval ->
    r <> ST.R_bitvector_64 ST.htval ->
    r <> ST.R_bitvector_64 ST.htinst ->
    r <> ST.R_bitvector_64 ST.sepc ->
    r <> ST.R_Privilege ST.cur_privilege ->
    r <> sail_pc_reg ->
    ST.register_lookup r s_pc = ST.register_lookup r s).
  { intros r Hsc Hms Hhs Hst Hht Hhi Hse Hpr Hpc.
    unfold s_pc. rewrite put_sail_pc_lookup_other by exact Hpc.
    rewrite Hhandler. now apply supervisor_interrupt_store_state_frame. }
  assert (Hpc_commit : R_pc body s_pc).
  { unfold R_pc, s_pc. rewrite sail_pc_put_pc. reflexivity. }
  assert (Hpriv_commit : R_privilege body s_pc).
  { unfold R_privilege, s_pc, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in *.
    rewrite put_sail_pc_lookup_other by discriminate. exact Hpriv. }
  assert (Hs_pc : s_pc = put_sail_pc s_handler (hart_pc body)) by reflexivity.
  clearbody s_pc.
  unfold body, trap_body_hart, take_trap in *.
  cbn beta zeta in *.
  rewrite Hselected in *.
  cbn [hart_csr] in *.
  destruct Hrel as
    [Hpc Hx _ Hmachine Hsuper Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  constructor.
  - exact Hpc_commit.
  - intro r. change (read_xreg h r = sail_xread s_pc r).
    rewrite (Hx r). unfold sail_xread.
    destruct (sail_xreg r) as [x |] eqn:Hxreg; [|reflexivity].
    symmetry. apply (Hframe (ST.R_bitvector_64 x));
      pose proof (sail_xreg_ordinal_range r x Hxreg) as Hrange;
      scalar_supervisor_distinct_from_ordinal Hrange.
  - exact Hpriv_commit.
  - destruct Hmachine as [Hmisa Hms0 Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by discriminate; assumption).
    rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hstatus.
  - destruct Hsuper as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by discriminate; assumption).
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hepc.
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hcause.
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hval.
  - destruct Hextra.
    constructor; rewrite Hframe by discriminate; assumption.
  - destruct Hcount. constructor; rewrite Hframe by discriminate; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by discriminate. exact Hinh.
  - intro r. change (hart_fregs h r = sail_fread s_pc r).
    rewrite (Hf r). unfold sail_fread.
    symmetry. apply (Hframe (ST.R_bitvector_64 (sail_freg r)));
      pose proof (sail_freg_num_range r) as Hrange;
      scalar_supervisor_distinct_from_ordinal Hrange.
  - unfold R_fcsr in *. rewrite Hframe by discriminate. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at. rewrite Hframe by discriminate. exact (Hcfg i).
    + unfold sail_pmpaddr_at. rewrite Hframe by discriminate. exact (Haddr i).
  - unfold R_wait, sail_hart_state in *. cbn [hart_wait].
    rewrite Hframe by discriminate. exact Hwait.
  - destruct Hboundary as [Hsbuf Htrig Hevents Help].
    constructor; [exact Hsbuf | | |]; rewrite Hframe by discriminate; assumption.
Qed.


Local Ltac scalar_supervisor_interrupt_project :=
  unfold supervisor_interrupt_store_state, ScalarAccessSupervisorTrap.supervisor_sync_store_state;
  cbn beta zeta;
  repeat rewrite register_lookup_set_other by reflexivity;
  rewrite register_lookup_set_same.

Theorem sail_supervisor_irq_body_R_hart h s irq :
  let cause := Sail.interruptType_bits_forwards (sail_interrupt_of irq) in
  let code := interrupt_code irq in
  let body := trap_body_hart h true code (Z_to_bv 64 0) in
  let inner := supervisor_interrupt_store_state s (hart_priv h) (sail_pc s) cause in
  R_hart h s ->
  hart_priv h <> PrivM ->
  bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  R_hart body (put_sail_pc inner (hart_pc body)).
Proof.
  intros cause code body inner Hrel Hnotm Hdeleg Hlegal Hsd.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  assert (Hpriv : R_privilege body inner).
  { unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg.
    change (ST.register_lookup sail_priv_reg_eb inner =
      MachineRegisterEquiv.sail_privilege_of (hart_priv body)).
    unfold inner. scalar_supervisor_interrupt_project.
    unfold body, trap_body_hart, take_trap. now rewrite Hselected. }
  assert (Hstatus : ST.register_lookup (ST.R_bitvector_64 ST.mstatus) inner =
      csr_mstatus (hart_csr body)).
  { unfold body, trap_body_hart, take_trap. rewrite Hselected.
    change (ST.register_lookup sail_mstatus_reg inner =
      mstatus_sync_sd (TrapEquivSupervisor.supervisor_trap_mstatus_pre
        (csr_mstatus (hart_csr h)) (hart_priv h))).
    unfold inner. scalar_supervisor_interrupt_project.
    unfold sail_mstatus_reg.
    rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)).
    rewrite ScalarAccessSupervisorTrap.supervisor_sync_status_agrees.
    symmetry. now apply TrapEquivSupervisor.supervisor_trap_mstatus_preserves_sd. }
  assert (Hcause : ST.register_lookup (ST.R_bitvector_64 ST.scause) inner =
      csr_scause (hart_csr body)).
  { unfold body, trap_body_hart, take_trap. rewrite Hselected.
    unfold inner. rewrite supervisor_interrupt_store_state_scause.
    unfold cause, code. destruct irq; apply bv_eq; vm_compute; reflexivity. }
  assert (Hepc : ST.register_lookup (ST.R_bitvector_64 ST.sepc) inner =
      csr_sepc (hart_csr body)).
  { unfold body, trap_body_hart, take_trap. rewrite Hselected.
    unfold inner. scalar_supervisor_interrupt_project.
    rewrite Hlegal. exact (eq_sym (rh_pc _ _ Hrel)). }
  assert (Hval : ST.register_lookup (ST.R_bitvector_64 ST.stval) inner =
      csr_stval (hart_csr body)).
  { unfold body, trap_body_hart, take_trap. rewrite Hselected.
    unfold inner. scalar_supervisor_interrupt_project.
    apply bv_eq. reflexivity. }
  exact (scalar_supervisor_interrupt_related_from_fields h s inner irq
    Hrel Hnotm Hdeleg eq_refl Hpriv Hstatus Hcause Hepc Hval).
Qed.
