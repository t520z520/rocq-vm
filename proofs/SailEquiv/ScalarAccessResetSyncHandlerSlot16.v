(** * Slot-16-safe Machine ECALL and EBREAK exception handling *)
From Stdlib Require Import List ZArith Lia Strings.String.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailIrqUpdate SailScalarPhysicalBus TrapEquivEntry PCBridge ClockBridge IrqEquivTimerProfile IrqEquivTrapBoundary
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro EcallEbreakEquiv_TrapDispatch
  ScalarAccessMachineSyncTrapSlot16Trace ScalarAccessPmpSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessReadMipSlot16Trace
  ScalarAccessExceptionControlSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_sync_safe_bind s A B (first : ST.M A) (next : A -> ST.M B)
    value out final :
  (exists trace, sail_run (with_registers reject_effects) first s value s trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  (exists trace, sail_run (with_registers reject_effects) (next value) s out final trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  exists trace, sail_run (with_registers reject_effects) (ST.Defs.bind first next)
    s out final trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros (ta & Ha & Hsa) (tb & Hb & Hsb). exists (ta ++ tb). split.
  - eapply sail_run_bind; eassumption.
  - apply Forall_app. auto.
Qed.

Local Lemma scalar_sync_virtual_delegate_false_slot16_safe s idx :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers reject_effects)
    (ST.Defs.and_boolM
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hedeleg))
        (fun v => ST.returnM (Sail.bit_to_bool (access_vec_dec v idx))))
      (Sail.inVirtualPrivilege tt)) s false s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hpriv. unfold ST.Defs.and_boolM.
  change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = ST.Machine) in Hpriv.
  eapply scalar_sync_safe_bind with
    (value := Sail.bit_to_bool
      (access_vec_dec (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
  - eapply scalar_sync_safe_bind.
    + exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s
        (ST.R_bitvector_64 ST.hedeleg)).
    + cbn beta zeta. exists []; split; [constructor|constructor].
  - cbn beta zeta. destruct (Sail.bit_to_bool
      (access_vec_dec (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
    + unfold Sail.inVirtualPrivilege. eexists. split.
      * eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hpriv. constructor.
      * repeat constructor.
    + exists []; split; [constructor|constructor].
Qed.

(** The generated delegate reads the actual exception type to select the
    medeleg bit.  In Machine mode it returns Machine for every cause. *)
Theorem sail_machine_exception_delegatee_slot16_safe_run s exc :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee exc ST.Machine) s ST.Machine s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv HS.
  destruct (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs
    reject_effects s HS) as (ts & Hs & Hsafe_s).
  unfold Sail.exception_delegatee.
  eapply scalar_sync_safe_bind
    with (value := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s).
  - exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s
      (ST.R_bitvector_64 ST.medeleg)).
  - cbn beta zeta. eapply scalar_sync_safe_bind with (value := false).
    + exact (scalar_sync_virtual_delegate_false_slot16_safe s
        (uint (Sail.exceptionType_bits_forwards exc)) Hpriv).
    + cbn beta zeta.
      destruct (Sail.bit_to_bool (access_vec_dec
        (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s)
        (uint (Sail.exceptionType_bits_forwards exc)))) eqn:Hselect.
      * eapply scalar_sync_safe_bind with (value := true).
        -- unfold ST.Defs.and_boolM. eapply scalar_sync_safe_bind with (value := true).
           ++ now exists ts.
           ++ cbn beta zeta. exists []; split; [constructor|constructor].
        -- cbn beta zeta. rewrite H_false. exists []; split; [constructor|constructor].
      * eapply scalar_sync_safe_bind with (value := false).
        -- unfold ST.Defs.and_boolM. eapply scalar_sync_safe_bind with (value := true).
           ++ now exists ts.
           ++ cbn beta zeta. exists []; split; [constructor|constructor].
        -- cbn beta zeta. exists []; split; [constructor|constructor].
Qed.

(** Given the checked inner trap run, append the actual cause-sensitive
    delegate and lift through [sail_machine_trap_handler_from_inner]. *)
Theorem sail_machine_sync_exception_handler_from_inner_slot16_safe_run
    s ctx pc dest post t_delegate t_inner :
  sail_run (with_registers reject_effects)
    (Sail.exception_delegatee (ST.ExceptionContext_trap ctx) ST.Machine)
    s ST.Machine s t_delegate ->
  Forall scalar_pmp_slot16_event_safe t_delegate ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Exception ctx) pc)
    s dest post t_inner ->
  Forall scalar_pmp_slot16_event_safe t_inner ->
  exists t_handler,
    sail_run (with_registers reject_effects)
      (Sail.exception_handler ST.Machine ctx pc) s dest post t_handler /\
    Forall scalar_pmp_slot16_event_safe t_handler.
Proof.
  intros Hdelegate Hsafe_delegate Hinner Hsafe_inner.
  exists (t_delegate ++ t_inner). split.
  - unfold Sail.exception_handler.
    eapply sail_run_bind; [exact Hdelegate|].
    cbn beta zeta. cbn [Sail.get_config_print_exception].
    exact (sail_machine_trap_handler_from_inner s (ST.Exception ctx) pc dest post t_inner Hinner).
  - apply Forall_app. split; assumption.
Qed.

(** Actual synchronous instruction path: the cause and tval are those of
    [k], the generated inner handler is the checked sync-trap core, and the
    selected handler returns the trap vector. *)
Theorem sail_machine_sync_instruction_exception_handler_slot16_safe_run
    board mem (k : MachineSyncInstruction) s pc dest :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 (sync_instruction_cause k)) = Some dest ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.exception_handler ST.Machine (sync_instruction_context k pc) pc)
      (s, mem) dest
      (sync_write_state s pc (Z_to_bv 6 (sync_instruction_cause k))
        (sync_instruction_tval k pc), mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpriv HS Hvec. destruct k.
  - assert (Hvec' : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
        (Sail.zero_extend' 64 (Z_to_bv 6 11 : mword 6)) = Some dest).
    { rewrite (zero_extend6_64 11 ltac:(lia)). exact Hvec. }
    destruct (sail_machine_sync_trap_core_slot16_safe_run s pc dest
      (Z_to_bv 6 11) (MachineWord.zeros 64) (ST.E_M_EnvCall tt) Hvec')
      as (ti & Hcore & Hsafe_core).
    rewrite <- trap_handler_ecall_machine_eq in Hcore.
    destruct (sail_machine_exception_delegatee_slot16_safe_run s
      (ST.E_M_EnvCall tt) Hpriv HS)
      as (td & Hdelegate & Hsafe_delegate).
    destruct (sail_machine_sync_exception_handler_from_inner_slot16_safe_run
      s (ecall_ctx ST.Machine) pc dest
      (sync_write_state s pc (Z_to_bv 6 11) (MachineWord.zeros 64))
      td ti Hdelegate Hsafe_delegate Hcore Hsafe_core)
      as (th & Hhandler & Hsafe_handler).
    exists th. split; [|exact Hsafe_handler].
    eapply (sail_run_embed (with_registers reject_effects)
      (sail_scalar_physical_effects board) (fun st => (st, mem))); [|exact Hhandler].
    intros U op before answer after Hop. destruct op;
      cbn [with_registers reject_effects] in Hop; try discriminate;
      inversion Hop; subst; reflexivity.
  - assert (Hvec' : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
        (Sail.zero_extend' 64 (Z_to_bv 6 3 : mword 6)) = Some dest).
    { rewrite (zero_extend6_64 3 ltac:(lia)). exact Hvec. }
    destruct (sail_machine_sync_trap_core_slot16_safe_run s pc dest
      (Z_to_bv 6 3) pc (ST.E_Breakpoint ST.Brk_Software) Hvec')
      as (ti & Hcore & Hsafe_core).
    rewrite <- trap_handler_ebreak_machine_eq in Hcore.
    destruct (sail_machine_exception_delegatee_slot16_safe_run s
      (ST.E_Breakpoint ST.Brk_Software) Hpriv HS)
      as (td & Hdelegate & Hsafe_delegate).
    destruct (sail_machine_sync_exception_handler_from_inner_slot16_safe_run
      s (ebreak_ctx ST.Machine pc) pc dest
      (sync_write_state s pc (Z_to_bv 6 3) pc)
      td ti Hdelegate Hsafe_delegate Hcore Hsafe_core)
      as (th & Hhandler & Hsafe_handler).
    exists th. split; [|exact Hsafe_handler].
    eapply (sail_run_embed (with_registers reject_effects)
      (sail_scalar_physical_effects board) (fun st => (st, mem))); [|exact Hhandler].
    intros U op before answer after Hop. destruct op;
      cbn [with_registers reject_effects] in Hop; try discriminate;
      inversion Hop; subst; reflexivity.
Qed.
