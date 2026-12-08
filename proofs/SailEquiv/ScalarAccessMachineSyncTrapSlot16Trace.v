(** * Slot 16 event safety for generated Machine-mode synchronous trap entry *)
From Stdlib Require Import List ZArith Strings.String.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun TrapEquivEntry
  TrapEquivRegisters IrqEquivTrapBoundary EcallEbreakEquiv SailIrqUpdate
  ScalarAccessPmpSlot16Trace ScalarAccessTryStepSlot16Trace.

Import ListNotations.

Local Lemma scalar_machine_sync_write_slot16_safe_run s pc cause tv :
  exists trace, sail_run (with_registers reject_effects)
    (sync_write_fragment cause tv pc) s tt (sync_write_state s pc cause tv) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  eexists. split.
  - unfold sync_write_fragment, sync_write_state.
    repeat frag_step.
    all: try (repeat (try (rewrite register_lookup_set_other by reflexivity);
                        try (rewrite register_lookup_set_same))).
    all: constructor.
  - repeat constructor.
Qed.

Local Lemma scalar_machine_track_trap_slot16_safe_run s cause :
  exists trace, sail_run (with_registers reject_effects)
    (Sail.track_trap ST.Machine false cause) s tt s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  assert (Hstatus : Sail.csr_name_map_backwards "mstatus"%string = ST.returnM (Z_to_bv 12 0x300))
    by (vm_compute; reflexivity).
  assert (Hstatus_hi : Sail.csr_name_map_backwards "mstatush"%string = ST.returnM (Z_to_bv 12 0x310))
    by (vm_compute; reflexivity).
  assert (Hcause : Sail.csr_name_map_backwards "mcause"%string = ST.returnM (Z_to_bv 12 0x342))
    by (vm_compute; reflexivity).
  assert (Htval : Sail.csr_name_map_backwards "mtval"%string = ST.returnM (Z_to_bv 12 0x343))
    by (vm_compute; reflexivity).
  assert (Hepc : Sail.csr_name_map_backwards "mepc"%string = ST.returnM (Z_to_bv 12 0x341))
    by (vm_compute; reflexivity).
  assert (Hsd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  eexists. split.
  - unfold Sail.track_trap, Sail.read_mstatus.
    rewrite Hstatus, Hstatus_hi, Hcause, Htval, Hepc, Hsd, SailIrqUpdate.H_false.
    cbn [Sail.long_csr_write_callback Sail.csr_write_callback Sail.trap_callback ST.Defs.bind0].
    repeat frag_step. constructor.
  - repeat constructor.
Qed.

Local Lemma scalar_machine_trap_vector_slot16_safe_run s cause dest :
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) cause = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.prepare_trap_vector ST.Machine cause) s dest s trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hvec.
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_mtvec_reg)
    as (t_vec & Hread & Hsafe).
  exists (t_vec ++ []). split; [|now rewrite app_nil_r].
  unfold Sail.prepare_trap_vector. eapply sail_run_bind; [exact Hread|].
  cbn beta iota zeta. rewrite Hvec. constructor.
Qed.

Theorem sail_machine_sync_trap_core_slot16_safe_run s pc dest cause tv exception :
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Sail.zero_extend' 64 cause) = Some dest ->
  exists trace, sail_run (with_registers reject_effects)
    (gen_sync_core cause tv pc exception) s dest (sync_write_state s pc cause tv) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hvec.
  set (post := sync_write_state s pc cause tv).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects s sail_priv_reg_eb)
    as (t_priv & Hpriv & Hsafe_priv).
  destruct (scalar_machine_sync_write_slot16_safe_run s pc cause tv)
    as (t_write & Hwrite & Hsafe_write).
  destruct (scalar_machine_track_trap_slot16_safe_run post cause)
    as (t_track & Htrack & Hsafe_track).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe reject_effects post sail_mcause_reg)
    as (t_cause & Hcause & Hsafe_cause).
  assert (Hcause_post : ST.register_lookup sail_mcause_reg post = Sail.zero_extend' 64 cause).
  { unfold post. now rewrite sync_write_state_mcause, sync_post_mcause_eq. }
  rewrite Hcause_post in Hcause.
  assert (Hvec_post : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg post)
      (Sail.zero_extend' 64 cause) = Some dest).
  { unfold post. now rewrite sync_write_state_preserves_mtvec. }
  destruct (scalar_machine_trap_vector_slot16_safe_run post _ dest Hvec_post)
    as (t_vec & Hvector & Hsafe_vec).
  exists (t_priv ++ [] ++ t_write ++ [] ++ [] ++ t_track ++ t_cause ++ t_vec ++ [] ++ []).
  split.
  - unfold gen_sync_core.
    eapply sail_run_bind with (tr1 := t_priv); [exact Hpriv|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite mit_disabled_eb; constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_write); [exact Hwrite|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite ce_sdtrig_eb; constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []); [constructor|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_track); [exact Htrack|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_cause); [exact Hcause|].
    cbn beta iota. eapply sail_run_bind with (tr1 := t_vec); [exact Hvector|].
    cbn beta iota. eapply sail_run_bind with (tr1 := []);
      [rewrite etrigger_disabled_eb; constructor|].
    constructor.
  - cbn [app]. rewrite !app_nil_r.
    repeat (apply Forall_app; split); assumption.
Qed.
