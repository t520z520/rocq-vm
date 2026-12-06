(** * Architectural state after a clocked synchronous access exception *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv TrapEquivEntry TrapEquivSupervisor EcallEbreakEquiv
  EcallEbreakEquiv_TrapDispatch IrqEquivTimerProfile IrqEquivTrapBoundary
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessTrapHandler
  ScalarAccessSupervisorTrap ScalarAccessOrdinaryTrapHandler
  ScalarAccessMachineTrapState ScalarAccessSupervisorTrapState ScalarAccessTrappedMacro
  BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require FloatEquiv_CmpClass Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require SailPostlude.

Local Ltac scalar_supervisor_project :=
  unfold supervisor_sync_store_state; cbn beta zeta;
  repeat first [rewrite register_lookup_set_same
               | rewrite register_lookup_set_other by reflexivity].

Local Lemma scalar_address_machine_trap_state h s code addr :
  let cs := hart_csr h in
  let htrap := apply_trap h false code addr in
  R_hart h s ->
  0 <= code < 64 ->
  (negb (bool_decide (hart_priv h = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  bv_bit (csr_mstatus cs) 39 = false ->
  bv_bit (csr_mstatus cs) 38 = false ->
  let s' := sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr in
  R_privilege htrap s' /\
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mcause) s' = csr_mcause (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mepc) s' = csr_mepc (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mtval) s' = csr_mtval (hart_csr htrap).
Proof.
  intros cs htrap Hrelation Hcode Hnondeleg Hlegal Hsd H39 H38 s'.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_privilege h s Hrelation) as Hpriv.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Hpriv_bits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
    priv_to_bv (hart_priv h)) by (destruct (hart_priv h); reflexivity).
  assert (Hvirt : Sail.privLevel_is_virtual (sail_privilege_of (hart_priv h)) = false)
    by (destruct (hart_priv h); reflexivity).
  assert (Hsd' := take_trap_mstatus_pre_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hnondeleg.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_mcause csr_mepc csr_mtval].
  unfold s'.
  repeat match goal with |- _ /\ _ => split end.
  - unfold R_privilege. rewrite sync_write_state_priv. reflexivity.
  - rewrite sync_write_state_mstatus.
    unfold sync_post_mstatus, sail_mstatus_reg, sail_priv_reg_eb.
    unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
    rewrite (R_mc_mstatus _ _ Hcs), Hpriv.
    change (sync_post_mstatus_word (csr_mstatus cs) (sail_privilege_of (hart_priv h)) =
      mstatus_sync_sd (take_trap_mstatus_pre (csr_mstatus cs) (hart_priv h))).
    now rewrite (sync_mstatus_word_eq _ _ _ Hpriv_bits Hvirt H39 H38), Hsd'.
  - rewrite sync_write_state_mcause, sync_post_mcause_eq, (zero_extend6_64 code Hcode). reflexivity.
  - rewrite sync_write_state_mepc, Hlegal. symmetry. exact Hpc.
  - apply sync_write_state_mtval.
Qed.

Local Lemma scalar_address_supervisor_trap_state h s code addr :
  let cs := hart_csr h in
  let htrap := apply_trap h false code addr in
  R_hart h s ->
  0 <= code < 64 ->
  hart_priv h <> PrivM ->
  bv_bit (csr_medeleg cs) (Z.to_N code) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  let s' := supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr in
  R_privilege htrap s' /\
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s' = csr_scause (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s' = csr_sepc (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s' = csr_stval (hart_csr htrap).
Proof.
  intros cs htrap Hrelation Hcode Hnotm Hdeleg Hlegal Hsd s'.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  assert (Hsd' := TrapEquivSupervisor.supervisor_trap_mstatus_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hselected.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_scause csr_sepc csr_stval].
  unfold s'.
  repeat match goal with |- _ /\ _ => split end.
  - unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg.
    change (ST.register_lookup sail_priv_reg_eb
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) = ST.Supervisor).
    scalar_supervisor_project. reflexivity.
  - change (ST.register_lookup sail_mstatus_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      mstatus_sync_sd (TrapEquivSupervisor.supervisor_trap_mstatus_pre (csr_mstatus cs) (hart_priv h))).
    scalar_supervisor_project.
    unfold sail_mstatus_reg. rewrite (R_mc_mstatus _ _ Hcs).
    now rewrite ScalarAccessSupervisorTrap.supervisor_sync_status_agrees, Hsd'.
  - change (ST.register_lookup ScalarAccessSupervisorTrap.sync_scause_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      Z_to_bv 64 code).
    now rewrite ScalarAccessSupervisorTrap.supervisor_sync_scause, (zero_extend6_64 code Hcode).
  - change (ST.register_lookup ScalarAccessSupervisorTrap.sync_sepc_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      legalize_epc (hart_pc h)).
    scalar_supervisor_project. rewrite Hlegal. symmetry. exact Hpc.
  - change (ST.register_lookup ScalarAccessSupervisorTrap.sync_stval_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) = addr).
    scalar_supervisor_project. reflexivity.
Qed.

Theorem scalar_address_exception_postlude_agrees board mem h s exc exception addr :
  let cs := hart_csr h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception addr in
  let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let trapped := apply_trap h false code addr in
  let raw_handler := if delegated
    then supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr
    else sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr in
  scalar_address_exception exc exception ->
  R_hart h s ->
  hart_wait h = false ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists handler trace,
    sail_run (sail_scalar_physical_effects board) (Sail.handle_exception ctx)
      (s, mem) tt (handler, mem) trace /\
    handler = put_sail_nextpc raw_handler (hart_pc trapped) /\
    ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None /\
    R_hart trapped (tick_clock_state (interrupt_try_step_state handler)).
Proof.
  intros cs code ctx delegated vec target_priv trapped raw_handler Hkind Hrel Hwait HS HEPC Hsd Hmachine Hvec Hclock.
  pose proof (R_hart_machine_csrs _ _ Hrel) as Hmcsrs.
  pose proof (R_hart_supervisor_csrs _ _ Hrel) as Hscsrs.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  pose proof (scalar_address_exception_code_range _ _ Hkind) as Hrange.
  pose proof (R_hart_active _ _ Hrel Hwait) as Hactive.
  pose proof (R_hart_no_trigger_index _ _ Hrel) as Htrigger.
  assert (Hdest : hart_pc trapped = trap_vector_pc vec false code).
  { unfold trapped, apply_trap, take_trap, vec, delegated, code, cs.
    cbn beta zeta. now destruct (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code exc)))%bool. }
  assert (Hlookup :
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s) = vec).
  { unfold vec. destruct delegated; [exact (R_sc_stvec _ _ Hscsrs)|exact (R_mc_mtvec _ _ Hmcsrs)]. }
  assert (Htvec : Sail.tvec_addr
    ((if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s))
    (Z_to_bv 64 code) = Some (hart_pc trapped)).
  { rewrite Hdest.
    destruct delegated; cbn beta iota in Hlookup |- *; rewrite Hlookup;
      destruct Hvec as [Hdirect|Hvectored].
    all: first [apply tvec_addr_sync_direct_agrees;
        now rewrite TrapEquivEntry.get_Mtvec_Mode_extract
      | apply tvec_addr_sync_vectored_agrees;
        [now rewrite TrapEquivEntry.get_Mtvec_Mode_extract|unfold code; destruct Hkind; reflexivity]]. }
  destruct (scalar_address_exception_handler_runs s (hart_priv h) (csr_medeleg cs)
    exc exception addr (sail_pc s) (hart_pc trapped) Hkind Hpriv HS
    (R_mc_medeleg _ _ Hmcsrs) Htvec) as (th & Hhandler).
  change (sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of (hart_priv h)) ctx (sail_pc s)) s
    (hart_pc trapped) raw_handler th) in Hhandler.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hhandler) as Hphysical.
  destruct (scalar_handle_exception_from_handler board mem s raw_handler (hart_priv h) ctx
    (hart_pc trapped) th Hpriv Hphysical) as (trace & Hrun).
  exists (put_sail_nextpc raw_handler (hart_pc trapped)), trace.
  split; [exact Hrun|]. split; [reflexivity|].
  destruct delegated eqn:Hselection.
  - unfold raw_handler. unfold delegated in Hselection.
    apply andb_true_iff in Hselection as [Hnotm Hdeleg].
    apply negb_true_iff in Hnotm. apply bool_decide_eq_false_1 in Hnotm.
    destruct (scalar_address_supervisor_trap_state h s code addr Hrel Hrange Hnotm Hdeleg HEPC Hsd)
      as (HP & HMS & Hcause & Hepc & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Hactive. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Htrigger. }
    eapply (scalar_supervisor_trap_clock_R_hart h s _ code addr Hrel Hwait Hnotm Hdeleg eq_refl
      HP HMS Hcause Hepc Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    assert (Hpriv_handler : ST.register_lookup sail_priv_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) = ST.Supervisor).
    { unfold supervisor_sync_store_state, sail_priv_reg.
      cbn beta zeta. apply register_lookup_set_same. }
    rewrite Hpriv_handler, supervisor_sync_store_state_frame by discriminate.
    exact Hclock.
  - unfold raw_handler.
    destruct (Hmachine eq_refl) as [H39 H38].
    destruct (scalar_address_machine_trap_state h s code addr Hrel Hrange Hselection HEPC Hsd H39 H38)
      as (HP & HMS & Hcause & Hepc & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Hactive. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Htrigger. }
    eapply (scalar_machine_trap_clock_R_hart h s _ code addr Hrel Hwait Hselection eq_refl
      HP HMS Hcause Hepc Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by discriminate.
    change (Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
      (ST.register_lookup sail_priv_reg_eb (sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr))
      = ('b"0")).
    now rewrite sync_write_state_priv.
Qed.
