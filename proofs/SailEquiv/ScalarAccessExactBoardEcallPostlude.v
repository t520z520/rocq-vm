(** The ECALL-specific generated exception handler and clock postlude. *)
From Stdlib Require Import List ZArith Lia Relations Bool.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import TrapEquivEntry.
From RocqVMProofs.SailEquiv Require Import TrapEquivSupervisor.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require Import IrqEquivTrapBoundary.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSupervisorTrap.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMachineTrapState.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSupervisorTrapState.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardDispatchEcall.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Module Ecall := ScalarAccessBoardDispatchEcall.

Theorem scalar_exact_ecall_postlude board mem h_read body :
  let priv := hart_priv h_read in
  let cs := hart_csr h_read in
  let exc := Ecall.ecall_exc priv in
  let code := exception_code exc in
  let ctx := ecall_ctx (sail_privilege_of priv) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap h_read false code (Z_to_bv 64 0) in
  R_hart h_read body ->
  hart_wait h_read = false ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_read) = hart_pc h_read ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
    target_priv = ('b"0") ->
  exists handler trace,
    sail_run (sail_scalar_physical_effects board) (Sail.handle_exception ctx)
      (body, mem) tt (handler, mem) trace /\
    handler = put_sail_nextpc
      (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
       else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))
      (hart_pc htrap) /\
    ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None /\
    R_hart htrap (tick_clock_state (interrupt_try_step_state handler)).
Proof.
  intros priv cs exc code ctx delegated vec target_priv htrap
    Hbody Hwait HS_body Hepc Hsd Hmachine Hmode_vec Hclock_body.
  assert (Hcode_range : 0 <= code < 64) by exact (Ecall.ecall_code_range priv).
  pose proof (R_hart_machine_csrs h_read body Hbody) as Hmcsrs.
  pose proof (R_hart_supervisor_csrs h_read body Hbody) as Hscsrs.
  pose proof (R_hart_privilege h_read body Hbody) as Hpriv.
  change (ST.register_lookup sail_priv_reg body = sail_privilege_of priv) in Hpriv.
  pose proof (R_hart_active h_read body Hbody Hwait) as Hactive_body.
  pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger_body.
  set (raw_handler := if delegated
    then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
    else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)).
  assert (Htvec : Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg body else ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 code) = Some (hart_pc htrap)).
  { assert (Htarget : hart_pc htrap = trap_vector_pc vec false code).
    { unfold htrap, apply_trap, take_trap, vec, delegated. cbn beta zeta.
      destruct (_ && _); reflexivity. }
    rewrite Htarget.
    destruct delegated; unfold vec in *.
    - unfold sail_stvec_reg. rewrite (R_sc_stvec _ _ Hscsrs).
      destruct Hmode_vec as [Hd | Hv].
      + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + apply tvec_addr_sync_vectored_agrees.
        * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        * unfold code, exc. destruct priv; vm_compute; reflexivity.
    - unfold sail_mtvec_reg. rewrite (R_mc_mtvec _ _ Hmcsrs).
      destruct Hmode_vec as [Hd | Hv].
      + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + apply tvec_addr_sync_vectored_agrees.
        * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        * unfold code, exc. destruct priv; vm_compute; reflexivity. }
  destruct (Ecall.ecall_exception_handler_runs body priv (csr_medeleg cs) (sail_pc body) (hart_pc htrap)
    Hpriv HS_body (R_mc_medeleg _ _ Hmcsrs) Htvec) as (th & Hhandler).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hhandler) as Hphysical.
  destruct (scalar_handle_exception_from_handler board mem body raw_handler priv ctx
    (hart_pc htrap) th Hpriv Hphysical) as (trace & Hrun).
  exists (put_sail_nextpc raw_handler (hart_pc htrap)), trace.
  split; [exact Hrun|]. split; [reflexivity|].
  destruct delegated eqn:Hselection.
  - unfold raw_handler. unfold delegated in Hselection.
    apply andb_true_iff in Hselection as [Hnotm Hdeleg].
    apply negb_true_iff in Hnotm. apply bool_decide_eq_false_1 in Hnotm.
    destruct (Ecall.ecall_supervisor_trap_state h_read body code Hbody Hcode_range Hnotm Hdeleg Hepc Hsd)
      as (HP & HMS & Hcause & Hepc' & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Hactive_body. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other,
        supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Htrigger_body. }
    eapply (scalar_supervisor_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
      Hbody Hwait Hnotm Hdeleg eq_refl HP HMS Hcause Hepc' Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    assert (Hpriv_handler : ST.register_lookup sail_priv_reg
      (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)) = ST.Supervisor).
    { unfold supervisor_sync_store_state, sail_priv_reg. cbn beta zeta. apply register_lookup_set_same. }
    change (Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
        (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
      (ST.register_lookup sail_priv_reg
        (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))) = ('b"0")).
    rewrite Hpriv_handler, supervisor_sync_store_state_frame by discriminate.
    exact Hclock_body.
  - unfold raw_handler.
    destruct (Hmachine eq_refl) as [Hmpv Hgva].
    destruct (Ecall.ecall_machine_trap_state h_read body code Hbody Hcode_range Hselection Hepc Hsd Hmpv Hgva)
      as (HP & HMS & Hcause & Hepc' & Hval).
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Hactive_body. }
    split.
    { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
        by (reflexivity || discriminate). exact Htrigger_body. }
    eapply (scalar_machine_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
      Hbody Hwait Hselection eq_refl HP HMS Hcause Hepc' Hval).
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by discriminate.
    change (Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
      (ST.register_lookup sail_priv_reg_eb (sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
      = ('b"0")).
    rewrite sync_write_state_priv. exact Hclock_body.
Qed.

