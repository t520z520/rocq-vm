(** * Slot 16 event safety for exceptions delegated to Supervisor mode *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun TrapEquivSupervisor
  EcallEbreakEquiv ScalarAccessSupervisorTrap ScalarAccessOrdinaryTrapHandler
  SailScalarPhysicalBus ClockBridge PCBridge MachineRegisterEquiv IrqEquivTimerProfile
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessSupervisorSyncTrapSlot16Trace ScalarAccessExceptionDelegateSlot16Trace
  ScalarAccessExceptionControlSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_address_exception_supervisor_slot16_safe_run s pm exc exception addr pc dest t_delegate :
  scalar_address_exception exc exception ->
  sail_run (with_registers reject_effects) (Sail.exception_delegatee exception (sail_privilege_of pm))
    s ST.Supervisor s t_delegate ->
  Forall scalar_pmp_slot16_event_safe t_delegate ->
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) (Z_to_bv 64 (exception_code exc)) = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of pm) (scalar_address_exception_context exception addr) pc)
    s dest (supervisor_sync_store_state s pm pc (Z_to_bv 6 (exception_code exc)) addr) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hkind Hdelegate Hsafe_delegate Hnotm Hpriv HS Hvec.
  pose proof (scalar_address_exception_code_range _ _ Hkind) as Hrange.
  rewrite <- (zero_extend6_64 (exception_code exc) Hrange) in Hvec.
  destruct (sail_supervisor_sync_trap_core_slot16_safe_run s pm pc dest _ addr exception
    Hnotm Hpriv HS Hvec) as (t_inner & Hinner & Hsafe_inner).
  rewrite <- (ScalarAccessOrdinaryTrapHandler.scalar_address_supervisor_trap_inner _ _ _ _ Hkind)
    in Hinner.
  exists (t_delegate ++ t_inner). split.
  - unfold Sail.exception_handler.
    eapply sail_run_bind; [exact Hdelegate|].
    cbn beta zeta. cbn [Sail.get_config_print_exception].
    now apply ScalarAccessSupervisorTrap.sail_supervisor_trap_handler_from_inner.
  - apply Forall_app. split; assumption.
Qed.

Corollary sail_scalar_handle_address_exception_supervisor_slot16_safe_run board mem s
    pm med exc exception addr dest :
  scalar_address_exception exc exception ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (exception_code exc)))%bool = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) (Z_to_bv 64 (exception_code exc)) = Some dest ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.handle_exception (scalar_address_exception_context exception addr))
      (s, mem) tt
      (put_sail_nextpc
        (supervisor_sync_store_state s pm (sail_pc s) (Z_to_bv 6 (exception_code exc)) addr) dest,
       mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hkind Hpriv HS Hmed Hsupervisor Hvec.
  assert (Hnotm : pm <> PrivM) by (intro Hm; subst pm; discriminate).
  destruct (sail_scalar_address_exception_delegate_slot16_safe_run s pm med exc exception
    Hkind Hpriv HS Hmed) as (t_delegate & Hdelegate & Hsafe_delegate).
  rewrite Hsupervisor in Hdelegate.
  destruct (sail_address_exception_supervisor_slot16_safe_run s pm exc exception addr (sail_pc s)
    dest t_delegate Hkind Hdelegate Hsafe_delegate Hnotm Hpriv HS Hvec)
    as (t_handler & Hhandler & Hsafe_handler).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hhandler) as Hphysical.
  rewrite <- Hpriv in Hphysical.
  exact (sail_scalar_handle_exception_slot16_safe_run board _ mem s _ dest t_handler
    Hphysical Hsafe_handler).
Qed.
