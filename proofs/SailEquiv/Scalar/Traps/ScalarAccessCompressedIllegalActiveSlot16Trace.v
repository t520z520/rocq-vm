(** * Slot 16 event safety for active compressed-illegal dispatch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus ClockBridge PCBridge JumpAlignment
  ScalarAccessPmaRangeComposition RvcAddiComposition MemComposition
  IrqEquivTimerProfile
  ScalarAccessPmpSlot16Trace ScalarAccessInterruptSlot16Trace ScalarAccessExactBoardAlignedRvcSlot16Trace
  EcallEbreakEquiv_CDecode.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_rvc_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac active_step H :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_active_compressed_illegal_slot16_safe_run board mem sampled fetched step_no half
    t_irq t_reenter t_fetch :
  let handle := sail_scalar_physical_effects board in
  let ins := ST.C_ILLEGAL half in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched ins fetched tr /\ Forall scalar_pmp_slot16_event_safe tr) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_irq ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists tr, sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, active_rvc_redirect_info half sampled ins ins false))
    (body, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros handle ins body Hc (td & Hd & Hsafe_decode) Hirq Hreenter Hfetch Hsafe_irq Hsafe_fetch Help.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter) as Hsafe_reenter.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_scalar_zca_slot16_safe_run board fetched mem Hc) as (tz & Hzca & Hsafe_zca).
  assert (Hlanding : exists tr, sail_run handle
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr).
  { eexists. split.
    - unfold Sail.is_landing_pad_expected.
      econstructor; [reflexivity|]. cbn beta. rewrite Help. constructor.
    - repeat constructor. }
  destruct Hlanding as (tlp & Hlp & Hsafe_lp).
  assert (Hexecute : sail_run handle (Sail.execute ins) (body, mem)
    (ST.Illegal_Instruction tt) (body, mem) []).
  { change (sail_run handle (ST.returnM (ST.Illegal_Instruction tt))
      (body, mem) (ST.Illegal_Instruction tt) (body, mem) []). constructor. }
  unfold Sail.run_hart_active. eexists. split.
  - active_reg.
    rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    active_reg. active_step Hirq.
    try rewrite mr_seq_return.
    active_reg. active_reg. unfold Sail.inVirtualPrivilege.
    active_reg.
    rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    active_reg. active_step Hreenter. active_step Hfetch.
    cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
    active_reg. active_reg. active_reg.
    unfold Sail.inVirtualPrivilege. active_reg.
    rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    active_step Hdec.
    cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
    active_step Hlp.
    cbn beta iota zeta.
    active_step Hzca.
    cbn beta iota zeta.
    active_reg.
    eapply run_lift_then_catch2; [scalar_rvc_no_extra | |].
    { econstructor; [reflexivity | constructor]. }
    cbn beta iota zeta.
    cbn [Sail.execute].
    eapply run_lift_then_catch; [scalar_rvc_no_extra | exact Hexecute |].
    cbn beta iota zeta. try rewrite mr_bind_return. constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Local Notation zero_half := (Z_to_bv 16 0).

Local Definition slot16_zero_decoder_state :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.
Local Definition slot16_zero_decoder_run :=
  run_sail 32 (with_registers reject_effects)
    (Sail.ext_decode_compressed zero_half) slot16_zero_decoder_state.
Local Definition slot16_zero_decoder_trace :=
  match slot16_zero_decoder_run with inl (_,_,tr) => tr | inr _ => [] end.

Local Lemma slot16_zero_decoder_fixture :
  slot16_zero_decoder_run =
    inl (ST.C_ILLEGAL zero_half, slot16_zero_decoder_state,
      slot16_zero_decoder_trace).
Proof. vm_compute. reflexivity. Qed.

Local Definition slot16_zero_read_is_misa (e : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match e with SI.IEvent (SI.RegRead r _) _ => r = sail_r_misa | _ => False end.

Local Lemma slot16_zero_decoder_reads_only_misa :
  Forall slot16_zero_read_is_misa slot16_zero_decoder_trace.
Proof. vm_compute. repeat constructor. Qed.

Theorem sail_decode_exact_illegal_zero_slot16_safe s :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed zero_half) s
    (ST.C_ILLEGAL zero_half) s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hmisa. exists slot16_zero_decoder_trace.
  split.
  - eapply replay_register_reads.
    + exact (run_sail_sound _ _ _ _ _ _ _ slot16_zero_decoder_fixture).
    + eapply Forall_impl; [|apply slot16_zero_decoder_reads_only_misa].
      intros [T oc ans] Hread. destruct oc; cbn in *; try contradiction.
      rewrite Hread. unfold slot16_zero_decoder_state.
      now rewrite register_lookup_set_same, Hmisa.
  - eapply Forall_impl; [|apply slot16_zero_decoder_reads_only_misa].
    intros [T oc ans] Hread. destruct oc; cbn in *; try contradiction. exact I.
Qed.

