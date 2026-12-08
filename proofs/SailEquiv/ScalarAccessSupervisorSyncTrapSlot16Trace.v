(** * Slot 16 event safety for supervisor synchronous trap register writes *)
From Stdlib Require Import List ZArith Strings.String.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun TrapEquivRegisters EcallEbreakEquiv
  MachineRegisterEquiv IrqEquivTimerProfile TrapEquivSupervisor SailIrqUpdate
  ScalarAccessSupervisorTrap ScalarAccessPmpSlot16Trace ScalarAccessExceptionDelegateSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessReadMipSlot16Trace.

Import ListNotations.

Local Ltac scalar_supervisor_lookups :=
  repeat first [rewrite register_lookup_set_same
               | rewrite register_lookup_set_other by reflexivity].

Local Lemma sail_supervisor_sync_write_slot16_safe_run s pm pc cause tv
    A (tail : ST.M A) (answer : A) finish :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  (exists trace, sail_run (with_registers reject_effects) tail
    (supervisor_sync_store_state s pm pc cause tv) answer finish trace /\
    Forall scalar_pmp_slot16_event_safe trace) ->
  exists trace, sail_run (with_registers reject_effects)
    (ScalarAccessSupervisorTrap.supervisor_sync_write cause tv pc tail)
    s answer finish trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hnotm Hpriv (t_tail & Htail & Hsafe_tail).
  assert (Hpriv_raw : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm)
    by exact Hpriv.
  destruct pm; [| |contradiction].
  all: eexists; split; [|shelve].
  all: unfold ScalarAccessSupervisorTrap.supervisor_sync_write, supervisor_sync_store_state,
    ScalarAccessSupervisorTrap.supervisor_sync_mstatus, Sail.inVirtualPrivilege.
  all: eapply SailRunNext with (v := ST.register_lookup ScalarAccessSupervisorTrap.sync_scause_reg s);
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

Local Lemma scalar_supervisor_track_trap_slot16_safe_run s cause :
  exists trace, sail_run (with_registers reject_effects)
    (Sail.track_trap ST.Supervisor false cause) s tt s trace /\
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

Local Ltac safe_return := exists []; split; constructor.

Theorem sail_supervisor_sync_trap_core_slot16_safe_run s pm pc dest cause addr exc :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) (Sail.zero_extend' 64 cause) = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (ScalarAccessSupervisorTrap.gen_supervisor_sync_trap cause addr pc exc) s dest
    (supervisor_sync_store_state s pm pc cause addr) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hnotm Hpriv HS Hvec.
  set (post := supervisor_sync_store_state s pm pc cause addr).
  assert (Hvec_post : Sail.tvec_addr (ST.register_lookup sail_stvec_reg post)
    (Sail.zero_extend' 64 cause) = Some dest).
  { unfold post. rewrite supervisor_sync_store_state_frame by discriminate. exact Hvec. }
  destruct (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs reject_effects s HS)
    as (t_s & Hs & Hsafe_s).
  destruct (scalar_supervisor_track_trap_slot16_safe_run post cause) as (t_track & Htrack & Hsafe_track).
  assert (Hvector : exists trace, sail_run (with_registers reject_effects)
      (Sail.prepare_trap_vector ST.Supervisor (Sail.zero_extend' 64 cause)) post dest post trace /\
      Forall scalar_pmp_slot16_event_safe trace).
  { destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post sail_stvec_reg)
      as (t_vec & Hread & Hsafe_vec).
    exists (t_vec ++ []). split; [|now rewrite app_nil_r].
    unfold Sail.prepare_trap_vector. eapply sail_run_bind; [exact Hread|].
    cbn beta iota zeta. rewrite Hvec_post. constructor. }
  unfold ScalarAccessSupervisorTrap.gen_supervisor_sync_trap.
  eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with
    (value := ST.register_lookup sail_priv_reg_eb s).
  { exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_priv_reg_eb). }
  cbn beta iota. eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind.
  { rewrite mit_disabled_eb. safe_return. }
  cbn beta iota.
  assert (Hmiddle : exists trace, sail_run (with_registers reject_effects)
      (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S) (fun enabled =>
        ST.Defs.bind (ST.Defs.assert_exp' enabled "no supervisor mode present for delegation"%string) (fun _ =>
          ScalarAccessSupervisorTrap.supervisor_sync_write cause addr pc
            (ST.Defs.bind (Sail.track_trap ST.Supervisor false cause) (fun _ =>
              ST.Defs.bind (ST.Defs.read_reg ScalarAccessSupervisorTrap.sync_scause_reg)
                (Sail.prepare_trap_vector ST.Supervisor))))))
      s dest post trace /\ Forall scalar_pmp_slot16_event_safe trace).
  2: {
    destruct Hmiddle as (t_middle & Hmiddle & Hsafe_middle).
    exists (t_middle ++ []). split; [|now rewrite app_nil_r].
    eapply sail_run_bind; [exact Hmiddle|].
    cbn beta iota. rewrite etrigger_disabled_eb. constructor.
  }
  eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with (value := true).
  { now exists t_s. }
  cbn beta iota. eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind.
  { safe_return. }
  cbn beta iota. eapply sail_supervisor_sync_write_slot16_safe_run; [exact Hnotm|exact Hpriv|].
  fold post. eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with (value := tt).
  { now exists t_track. }
  cbn beta iota. eapply ScalarAccessExceptionDelegateSlot16Trace.scalar_delegate_safe_bind with
    (value := ST.register_lookup ScalarAccessSupervisorTrap.sync_scause_reg post).
  { exact (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post
      ScalarAccessSupervisorTrap.sync_scause_reg). }
  cbn beta iota.
  assert (Hcause_post : ST.register_lookup ScalarAccessSupervisorTrap.sync_scause_reg post =
      Sail.zero_extend' 64 cause).
  { unfold post. apply ScalarAccessSupervisorTrap.supervisor_sync_scause. }
  rewrite Hcause_post. exact Hvector.
Qed.
