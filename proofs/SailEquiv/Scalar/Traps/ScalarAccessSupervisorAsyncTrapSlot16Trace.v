(** * Slot 16 event safety for generated Supervisor interrupt delivery *)
From Stdlib Require Import List ZArith Strings.String.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun TrapEquivRegisters EcallEbreakEquiv
  MachineRegisterEquiv IrqEquivTimerProfile TrapEquivSupervisor SailIrqUpdate
  PCBridge SailScalarPhysicalBus ScalarAccessPmaRangeComposition TrapEquivMtiRun
  ScalarAccessSupervisorInterruptRun ScalarAccessSupervisorTrap ScalarAccessPmpSlot16Trace ScalarAccessExceptionDelegateSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessReadMipSlot16Trace.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

Local Ltac scalar_supervisor_lookups :=
  repeat first [rewrite register_lookup_set_same
               | rewrite register_lookup_set_other by reflexivity].

Local Lemma sail_supervisor_interrupt_write_slot16_safe_run s pm pc cause
    A (tail : ST.M A) (answer : A) finish :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  (exists trace, sail_run (with_registers reject_effects) tail
    (supervisor_interrupt_store_state s pm pc cause) answer finish trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  exists trace, sail_run (with_registers reject_effects)
    (ScalarAccessSupervisorInterruptRun.supervisor_interrupt_write cause pc tail)
    s answer finish trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hnotm Hpriv (t_tail & Htail & Hsafe_tail).
  assert (Hpriv_raw : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm)
    by exact Hpriv.
  destruct pm; [| |contradiction].
  all: eexists; split; [|shelve].
  all: unfold ScalarAccessSupervisorInterruptRun.supervisor_interrupt_write, supervisor_interrupt_store_state,
    ScalarAccessSupervisorInterruptRun.supervisor_interrupt_spp_action, supervisor_sync_store_state,
    ScalarAccessSupervisorTrap.supervisor_sync_mstatus, Sail.inVirtualPrivilege.
  all: eapply SailRunNext with (v := ST.register_lookup supervisor_interrupt_scause_reg s);
    [reflexivity|].
  all: cbn beta iota zeta.
  all: repeat first [(eapply SailRunNext; [reflexivity|]); cbn beta iota zeta
                    | rewrite bind_returnM_frag; cbn beta iota zeta
                    | progress scalar_supervisor_lookups
                    | rewrite Hpriv
                    | rewrite Hpriv_raw
                    | progress cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm
                        ScalarAccessSupervisorTrap.supervisor_spp_action sail_privilege_of
                        Sail.privLevel_is_virtual Sail.bool_to_bit]].
  all: exact Htail.
  Unshelve. all: repeat first [exact Hsafe_tail | constructor].
Qed.

Local Lemma scalar_supervisor_track_interrupt_slot16_safe_run s cause :
  exists trace, sail_run (with_registers reject_effects)
    (Sail.track_trap ST.Supervisor true cause) s tt s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  assert (Hstatus : Sail.csr_name_map_backwards "mstatus"%string = ST.returnM (Z_to_bv 12 0x300))
    by (vm_compute; reflexivity).
  assert (Hstatus_hi : Sail.csr_name_map_backwards "mstatush"%string = ST.returnM (Z_to_bv 12 0x310))
    by (vm_compute; reflexivity).
  assert (Hcause : Sail.csr_name_map_backwards "scause"%string = ST.returnM (Z_to_bv 12 0x142))
    by (vm_compute; reflexivity).
  assert (Htval : Sail.csr_name_map_backwards "stval"%string = ST.returnM (Z_to_bv 12 0x143))
    by (vm_compute; reflexivity).
  assert (Hepc : Sail.csr_name_map_backwards "sepc"%string = ST.returnM (Z_to_bv 12 0x141))
    by (vm_compute; reflexivity).
  assert (Hsd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  eexists. split.
  - unfold Sail.track_trap, Sail.read_mstatus.
    rewrite Hstatus, Hstatus_hi, Hcause, Htval, Hepc, Hsd, SailIrqUpdate.H_false.
    cbn [Sail.long_csr_write_callback Sail.csr_write_callback Sail.trap_callback ST.Defs.bind0].
    repeat frag_step. constructor.
  - repeat constructor.
Qed.

Local Lemma scalar_supervisor_interrupt_safe_bind s s1 A B (first : ST.M A) (next : A -> ST.M B)
    value out final :
  (exists trace, sail_run (with_registers reject_effects) first s value s1 trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  (exists trace, sail_run (with_registers reject_effects) (next value) s1 out final trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  exists trace, sail_run (with_registers reject_effects) (ST.Defs.bind first next)
    s out final trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros (t_first & Hfirst & Hsafe_first) (t_next & Hnext & Hsafe_next).
  exists (t_first ++ t_next). split.
  - eapply sail_run_bind; [exact Hfirst|exact Hnext].
  - apply Forall_app. split; assumption.
Qed.

Theorem sail_supervisor_interrupt_inner_slot16_safe_run intr s pm pc dest :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s)
    (supervisor_interrupt_cause intr) = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) pc) s dest
    (supervisor_interrupt_store_state s pm pc (Sail.interruptType_bits_forwards intr)) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hnotm Hpriv HS Hvec. rewrite supervisor_interrupt_inner_eq.
  set (cause := Sail.interruptType_bits_forwards intr).
  set (post := supervisor_interrupt_store_state s pm pc cause).
  assert (Hcause_post : ST.register_lookup supervisor_interrupt_scause_reg post =
      supervisor_interrupt_cause intr).
  { unfold post, cause, supervisor_interrupt_cause.
    rewrite supervisor_interrupt_store_state_scause. reflexivity. }
  assert (Hvec_post : Sail.tvec_addr (ST.register_lookup sail_stvec_reg post)
      (supervisor_interrupt_cause intr) = Some dest).
  { unfold post. rewrite supervisor_interrupt_store_state_frame by discriminate. exact Hvec. }
  assert (Hvector : exists trace, sail_run (with_registers reject_effects)
      (Sail.prepare_trap_vector ST.Supervisor (supervisor_interrupt_cause intr)) post dest post trace /\
      Forall scalar_pmp_slot16_event_safe trace).
  { destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post sail_stvec_reg)
      as (t_vec & Hread & Hsafe_vec).
    exists (t_vec ++ []). split; [|now rewrite app_nil_r].
    unfold Sail.prepare_trap_vector. eapply sail_run_bind; [exact Hread|].
    cbn beta iota zeta. rewrite Hvec_post. constructor. }
  set (tail := ST.Defs.bind (Sail.track_trap ST.Supervisor true cause) (fun _ =>
    ST.Defs.bind (ST.Defs.read_reg supervisor_interrupt_scause_reg) (fun scause =>
      Sail.prepare_trap_vector ST.Supervisor scause))).
  assert (Htail : exists trace, sail_run (with_registers reject_effects) tail post dest post trace /\
      Forall scalar_pmp_slot16_event_safe trace).
  { unfold tail.
    eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with (value := tt).
    { exact (scalar_supervisor_track_interrupt_slot16_safe_run post cause). }
    cbn beta iota.
    eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with
      (value := ST.register_lookup supervisor_interrupt_scause_reg post).
    { exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post
        supervisor_interrupt_scause_reg). }
    cbn beta iota. rewrite Hcause_post. exact Hvector. }
  unfold gen_supervisor_interrupt_core. rewrite TrapEquivMtiRun.hs_zicfilp.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt orb
    Sail.generate_trap_event Sail.generate_event ST.Defs.bind ST.Defs.returnm ST.Interface.iMon_bind
    ST.returnM].
  repeat rewrite bind_returnM_frag.
  eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with
    (value := ST.register_lookup sail_priv_reg_eb s).
  { exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_priv_reg_eb). }
  cbn beta. rewrite TrapEquivMtiRun.prev_break, bind_returnM_frag.
  eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind.
  { rewrite mit_disabled_eb. exists []; split; constructor. }
  cbn beta.
  eapply scalar_supervisor_interrupt_safe_bind with (value := dest) (s1 := post).
  - eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with (value := true).
    { exact (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs reject_effects s HS). }
    cbn beta. eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind.
    { exists []; split; constructor. }
    cbn beta. eapply sail_supervisor_interrupt_write_slot16_safe_run; eassumption.
  - cbn beta. rewrite TrapEquivMtiRun.itrigger_disabled, bind_returnM_frag.
    exists []; split; constructor.
Qed.

Theorem sail_scalar_handle_supervisor_interrupt_slot16_safe_run board mem s pm intr dest :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) (supervisor_interrupt_cause intr) = Some dest ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.handle_interrupt intr ST.Supervisor) (s, mem) tt
    (put_sail_nextpc (supervisor_interrupt_store_state s pm (sail_pc s) (Sail.interruptType_bits_forwards intr)) dest, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hnotm Hpriv HS Hvec.
  destruct (sail_supervisor_interrupt_inner_slot16_safe_run intr s pm (sail_pc s) dest Hnotm Hpriv HS Hvec)
    as (t_inner & Hinner & Hsafe_inner).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_pc_reg)
    as (t_pc & Hpc & Hsafe_pc).
  assert (Hlocal : exists trace, sail_run (with_registers reject_effects)
    (Sail.handle_interrupt intr ST.Supervisor) s tt
    (put_sail_nextpc (supervisor_interrupt_store_state s pm (sail_pc s) (Sail.interruptType_bits_forwards intr)) dest) trace /\
    Forall scalar_pmp_slot16_event_safe trace).
  { unfold Sail.handle_interrupt. eexists. split.
    - eapply sail_run_bind; [exact Hpc|].
      eapply sail_run_bind.
      + exact (sail_supervisor_trap_handler_from_interrupt_inner s intr (sail_pc s) dest _ _ Hinner).
      + econstructor; [reflexivity|constructor].
    - apply Forall_app. split; [exact Hsafe_pc|].
      apply Forall_app. split; [exact Hsafe_inner|].
      repeat constructor. }
  destruct Hlocal as (trace & Hlocal & Hsafe).
  exists trace. split; [|exact Hsafe].
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hlocal).
Qed.
