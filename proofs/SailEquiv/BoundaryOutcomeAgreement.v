From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SeqMacroOutcome.

Open Scope Z_scope.

Definition sail_exception_outcome (ctx : ST.ExceptionContext) : HartOutcome :=
  let trap := ST.ExceptionContext_trap ctx in
  HTrap false (uint (Sail.exceptionType_bits_forwards trap))
    (Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo ctx))).

(* This uses the typed generated Step before its postlude. The target disables
   Hypervisor context rewriting and supports WFI. *)
Definition sail_architectural_outcome (initial : ST.HartState) (step : ST.Step) :
    option HartOutcome :=
  match step with
  | ST.Step_Pending_Interrupt (irq, _) =>
      Some (HTrap true (uint (Sail.interruptType_bits_forwards irq)) (Z_to_bv 64 0))
  | ST.Step_Fetch_Failure ctx => Some (sail_exception_outcome ctx)
  | ST.Step_Execute (ST.Trap (_, ctx, _), _) => Some (sail_exception_outcome ctx)
  | ST.Step_Execute (ST.Illegal_Instruction tt, info) =>
      Some (sail_exception_outcome (Sail.make_instr_exception_context
        (ST.E_Illegal_Instr tt) (Sail.zero_extend' 64 (ST.instr_info_instbits info))))
  | ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, _) => Some HWfiEntered
  | ST.Step_Waiting ST.WAIT_WFI => Some HWfiIdle
  | ST.Step_Execute (ST.Retire_Success tt, _) =>
      match initial with
      | ST.HART_ACTIVE tt => Some HRetired
      | ST.HART_WAITING (ST.WAIT_WFI, _) => Some HWfiWake
      | _ => None
      end
  | _ => None
  end.

Definition sail_macro_observes_hart_outcome {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s b waiting trace outcome : Prop :=
  let initial := ST.register_lookup (ST.R_HartState ST.hart_state) s in
  exists observed,
    sail_macro_observation handle step_no exit_wait initial s b waiting trace observed /\
    sail_architectural_outcome initial (smo_raw_step observed) = Some outcome.

Lemma sail_macro_hart_outcome_unique {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait tick
    s b waiting s' b' trace outcome_a outcome_b :
  sail_macro_step handle step_no exit_wait tick s b waiting s' b' trace ->
  sail_macro_observes_hart_outcome handle step_no exit_wait s b waiting trace outcome_a ->
  sail_macro_observes_hart_outcome handle step_no exit_wait s b waiting trace outcome_b ->
  outcome_a = outcome_b.
Proof.
  intros Hstep [obs_a [Ha Heqa]] [obs_b [Hb Heqb]].
  pose proof (sail_macro_observation_unique handle step_no exit_wait tick
    _ s b waiting s' b' trace waiting s' b' trace Hstep Hstep obs_a obs_b Ha Hb) as ->.
  congruence.
Qed.
