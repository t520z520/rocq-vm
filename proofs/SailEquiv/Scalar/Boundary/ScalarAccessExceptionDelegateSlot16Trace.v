(** * Slot 16 event safety for synchronous exception delegation *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate ClockBridge
  MachineRegisterEquiv IrqEquivTimerProfile ScalarAccessOrdinaryTrapHandler
  ScalarAccessPmpSlot16Trace ScalarAccessTryStepSlot16Trace ScalarAccessReadMipSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_delegate_safe_bind s A B (first : ST.M A) (next : A -> ST.M B)
    value out final :
  (exists trace, sail_run (with_registers reject_effects) first s value s trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  (exists trace, sail_run (with_registers reject_effects) (next value) s out final trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  exists trace, sail_run (with_registers reject_effects) (ST.Defs.bind first next)
    s out final trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros (t_first & Hfirst & Hsafe_first) (t_next & Hnext & Hsafe_next).
  exists (t_first ++ t_next). split.
  - eapply sail_run_bind; [exact Hfirst|exact Hnext].
  - apply Forall_app. split; assumption.
Qed.

Local Ltac safe_return := exists []; split; constructor.

Local Lemma sail_scalar_virtual_exception_delegate_slot16_safe_run s pm idx :
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  exists trace, sail_run (with_registers reject_effects)
    (ST.Defs.and_boolM
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hedeleg))
        (fun v => ST.returnM (Sail.bit_to_bool (access_vec_dec v idx))))
      (Sail.inVirtualPrivilege tt))
    s false s trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hpriv.
  change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm) in Hpriv.
  unfold ST.Defs.and_boolM.
  eapply scalar_delegate_safe_bind with
    (value := Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
  - eapply scalar_delegate_safe_bind.
    + apply ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe.
    + cbn beta zeta. safe_return.
  - cbn beta zeta.
    destruct (Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
    + unfold Sail.inVirtualPrivilege. eexists. split.
      * eapply SailRunNext; [reflexivity|].
        cbn beta zeta. rewrite Hpriv. destruct pm; constructor.
      * repeat constructor.
    + safe_return.
Qed.

Theorem sail_scalar_address_exception_delegate_slot16_safe_run s pm med exc exception :
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (exception_code exc)))%bool in
  scalar_address_exception exc exception ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee exception (sail_privilege_of pm))
    s (if delegated then ST.Supervisor else ST.Machine) s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros delegated Hkind Hpriv HS Hmed.
  unfold delegated. rewrite <- (ScalarAccessOrdinaryTrapHandler.scalar_address_exception_delegate_bit
    _ _ med Hkind).
  destruct (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs reject_effects s HS)
    as (t_s & Hs & Hsafe_s).
  unfold Sail.exception_delegatee at 1.
  eapply scalar_delegate_safe_bind with (value := med).
  - rewrite <- Hmed.
    exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s
      (ST.R_bitvector_64 ST.medeleg)).
  - cbn beta zeta. eapply scalar_delegate_safe_bind with (value := false).
    + exact (sail_scalar_virtual_exception_delegate_slot16_safe_run s pm
        (uint (Sail.exceptionType_bits_forwards exception)) Hpriv).
    + cbn beta zeta.
      destruct (Sail.bit_to_bool (@access_vec_dec 64 med
        (uint (Sail.exceptionType_bits_forwards exception)))) eqn:Hselected.
      * eapply scalar_delegate_safe_bind with (value := true).
        -- unfold ST.Defs.and_boolM. eapply scalar_delegate_safe_bind with (value := true).
           ++ now exists t_s.
           ++ cbn beta zeta. safe_return.
        -- cbn beta zeta. rewrite H_false. destruct pm; safe_return.
      * eapply scalar_delegate_safe_bind with (value := false).
        -- unfold ST.Defs.and_boolM. eapply scalar_delegate_safe_bind with (value := true).
           ++ now exists t_s.
           ++ cbn beta zeta. safe_return.
        -- cbn beta zeta. destruct pm; safe_return.
Qed.
