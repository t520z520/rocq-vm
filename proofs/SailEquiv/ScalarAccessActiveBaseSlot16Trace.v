(** * Slot 16 event safety for the active base-instruction shell *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ClockBridge PCBridge ActiveOpImm MemComposition SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessExecuteLoad BoundaryOutcomeAgreement SailRunDeterminism
  ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_active_reg Hnoextra Hread :=
  eapply run_lift_then_catch; [exact Hnoextra |
    econstructor; [apply Hread | constructor] | cbn beta iota zeta].

Local Ltac scalar_active_step Hnoextra Hrun :=
  eapply run_lift_then_catch; [exact Hnoextra | exact Hrun | cbn beta iota zeta].

Theorem sail_run_hart_active_scalar_base_slot16_safe {B : Type}
    (handle : effect_handler_on (ST.regstate * B))
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (read_reg : forall r kind s b,
      handle _ (SI.RegRead r kind) (s, b) = Some (ST.register_lookup r s, (s, b)))
    (write_reg : forall r kind value s b,
      handle _ (SI.RegWrite r kind value) (s, b) = Some (tt, (ST.register_set r value s, b)))
    s b fetched bfetched decoded bdecoded s_body b_body step_no word instruction
    reentrant t_irq t_reenter t_fetch t_decode t_exec {outcome : ST.ExecutionResult} :
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, b) None (s, b) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, b) reentrant (s, b) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, b) (ST.F_Base word) (fetched, bfetched) t_fetch ->
  sail_run handle (Sail.ext_decode word)
    (fetched, bfetched) instruction (decoded, bdecoded) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) decoded = ('b"0") ->
  (match outcome with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run handle (Sail.execute instruction)
    (put_sail_nextpc decoded (@add_vec_int 64 (sail_pc decoded) 4), bdecoded)
    outcome (s_body, b_body) t_exec ->
  Forall scalar_pmp_slot16_event_safe t_irq ->
  Forall scalar_pmp_slot16_event_safe t_reenter ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_decode ->
  Forall scalar_pmp_slot16_event_safe t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (s, b)
    (ST.Step_Execute (outcome, active_base_instruction_info s word instruction reentrant))
    (s_body, b_body) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hirq Hreenter Hfetch Hdecode Help Hdirect Hexec
    Hsafe_irq Hsafe_reenter Hsafe_fetch Hsafe_decode Hsafe_exec.
  assert (Hlanding : exists tr, sail_run handle (Sail.is_landing_pad_expected tt)
    (decoded, bdecoded) false (decoded, bdecoded) tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { eexists. split.
    - unfold Sail.is_landing_pad_expected.
      econstructor; [apply read_reg |]. cbn beta. rewrite Help. constructor.
    - repeat constructor. }
  destruct Hlanding as (tlp & Hlp & Hsafe_lp).
  unfold Sail.run_hart_active.
  eexists. split.
  - scalar_active_reg no_extra read_reg.
    rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    scalar_active_reg no_extra read_reg. scalar_active_step no_extra Hirq.
    try rewrite mr_seq_return.
    scalar_active_reg no_extra read_reg. scalar_active_reg no_extra read_reg.
    unfold Sail.inVirtualPrivilege. scalar_active_reg no_extra read_reg.
    rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    scalar_active_reg no_extra read_reg.
    scalar_active_step no_extra Hreenter. scalar_active_step no_extra Hfetch.
    cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
    scalar_active_reg no_extra read_reg. scalar_active_reg no_extra read_reg.
    scalar_active_reg no_extra read_reg.
    unfold Sail.inVirtualPrivilege. scalar_active_reg no_extra read_reg.
    rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. try rewrite mr_seq_return.
    scalar_active_step no_extra Hdecode.
    cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
    unfold ST.Defs.and_boolM.
    eapply run_lift_then_catch2; [exact no_extra | exact Hlp |].
    cbn beta iota zeta. rewrite mr_bind_returnm.
    scalar_active_reg no_extra read_reg.
    eapply run_lift_then_catch2; [exact no_extra | |].
    { econstructor; [apply write_reg | constructor]. }
    cbn beta iota zeta.
    scalar_active_step no_extra Hexec.
    destruct outcome; try contradiction; constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

