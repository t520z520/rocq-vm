From Stdlib Require Import List ZArith Bool.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailRunDeterminism SailStepObservation.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(** Constructor class is kept separate from trap cause. Trigger and external
    extension paths are explicit; they are not silently treated as ISA traps
    or as retired instructions. *)
Inductive SailStepClass :=
| ObsInstruction
| ObsWaitEntry
| ObsWaitIdle
| ObsWaitResume
| ObsWaitExitOrResume
| ObsPendingInterrupt
| ObsPendingTrigger
| ObsFetchTrigger
| ObsExecuteTrigger
| ObsFetchFailure
| ObsExternalFetchFailure
| ObsExecuteTrap
| ObsExecuteFault
| ObsExternalExecuteFailure
| ObsExecuteAsUnsupported
| ObsOther.

Inductive SailStepCause :=
| CauseSynchronous (cause : ST.ExceptionType)
| CauseAsynchronous (intr : ST.InterruptType) (target : ST.Privilege).

Inductive SailWfiPhase :=
| WfiEntered
| WfiIdle
| WfiWoken
| WfiExitOrWake
| WfiForcedTrap.

Definition sail_step_retired (step : ST.Step) : bool :=
  match step with
  | ST.Step_Execute (ST.Retire_Success tt, _) => true
  | ST.Step_Execute (ST.Enter_Wait wr, _) =>
      if Sail.wait_is_nop wr then true else false
  | _ => false
  end.

Definition sail_step_cause (step : ST.Step) : option SailStepCause :=
  match step with
  | ST.Step_Pending_Interrupt (intr, target) =>
      Some (CauseAsynchronous intr target)
  | ST.Step_Fetch_Failure ctx =>
      Some (CauseSynchronous (ST.ExceptionContext_trap ctx))
  | ST.Step_Execute (ST.Trap (target, ctx, _pc), _info) =>
      Some (CauseSynchronous (ST.ExceptionContext_trap ctx))
  | ST.Step_Execute (ST.Illegal_Instruction tt, _info) =>
      Some (CauseSynchronous (ST.E_Illegal_Instr tt))
  | ST.Step_Execute (ST.Virtual_Instruction tt, _info) =>
      Some (CauseSynchronous (ST.E_Virtual_Instr tt))
  | _ => None
  end.

Definition sail_step_class
    (initial : ST.HartState) (exit_wait : bool) (step : ST.Step) : SailStepClass :=
  match initial, step with
  | ST.HART_ACTIVE tt, ST.Step_Execute (ST.Retire_Success tt, _) =>
      ObsInstruction
  | ST.HART_ACTIVE tt, ST.Step_Execute (ST.Enter_Wait _, _) =>
      ObsWaitEntry
  | ST.HART_WAITING (ST.WAIT_WFI, _),
      ST.Step_Execute (ST.Retire_Success tt, _) =>
      if exit_wait then ObsWaitExitOrResume else ObsWaitResume
  | ST.HART_WAITING (_, _), ST.Step_Execute (ST.Retire_Success tt, _) =>
      ObsWaitResume
  | ST.HART_WAITING (_, _), ST.Step_Waiting _ => ObsWaitIdle
  | _, ST.Step_Pending_Interrupt _ => ObsPendingInterrupt
  | _, ST.Step_Pending_Trigger _ => ObsPendingTrigger
  | _, ST.Step_Fetch_Trigger _ => ObsFetchTrigger
  | _, ST.Step_Ext_Fetch_Failure _ => ObsExternalFetchFailure
  | _, ST.Step_Fetch_Failure _ => ObsFetchFailure
  | _, ST.Step_Execute (ST.Trap _, _) => ObsExecuteTrap
  | _, ST.Step_Execute (ST.Illegal_Instruction _, _) => ObsExecuteFault
  | _, ST.Step_Execute (ST.Virtual_Instruction _, _) => ObsExecuteFault
  | _, ST.Step_Execute (ST.PendingTrigger _, _) => ObsExecuteTrigger
  | _, ST.Step_Execute (ST.Ext_CSR_Check_Failure _, _) =>
      ObsExternalExecuteFailure
  | _, ST.Step_Execute (ST.Ext_ControlAddr_Check_Failure _, _) =>
      ObsExternalExecuteFailure
  | _, ST.Step_Execute (ST.Ext_DataAddr_Check_Failure _, _) =>
      ObsExternalExecuteFailure
  | _, ST.Step_Execute (ST.Ext_XRET_Priv_Failure _, _) =>
      ObsExternalExecuteFailure
  | _, ST.Step_Execute (ST.ExecuteAs _, _) => ObsExecuteAsUnsupported
  | _, ST.Step_Execute _ => ObsOther
  | _, ST.Step_Waiting _ => ObsWaitIdle
  end.

Definition sail_wfi_phase
    (initial : ST.HartState) (exit_wait : bool) (step : ST.Step)
    : option SailWfiPhase :=
  match initial, step with
  | ST.HART_ACTIVE tt, ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, _) =>
      Some WfiEntered
  | ST.HART_WAITING (ST.WAIT_WFI, _), ST.Step_Waiting ST.WAIT_WFI =>
      Some WfiIdle
  | ST.HART_WAITING (ST.WAIT_WFI, _), ST.Step_Execute (ST.Retire_Success tt, _) =>
      Some (if exit_wait then WfiExitOrWake else WfiWoken)
  | ST.HART_WAITING (ST.WAIT_WFI, _), ST.Step_Execute (ST.Illegal_Instruction tt, _) =>
      Some WfiForcedTrap
  | _, _ => None
  end.

Record SailMacroOutcomeObservation := {
  smo_raw_step : ST.Step;
  smo_class : SailStepClass;
  smo_retired : bool;
  smo_waiting_after : bool;
  smo_wfi_phase : option SailWfiPhase;
  smo_cause : option SailStepCause
}.

Definition observe_sail_macro_outcome
    (initial : ST.HartState) (exit_wait waiting_after : bool)
    (step : ST.Step) : SailMacroOutcomeObservation :=
  {| smo_raw_step := step;
     smo_class := sail_step_class initial exit_wait step;
     smo_retired := sail_step_retired step;
     smo_waiting_after := waiting_after;
     smo_wfi_phase := sail_wfi_phase initial exit_wait step;
     smo_cause := sail_step_cause step |}.

Definition sail_macro_observation {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait
    initial s b waiting trace (obs : SailMacroOutcomeObservation) : Prop :=
  ST.register_lookup (ST.R_HartState ST.hart_state) s = initial /\
  exists step middle before after,
    sail_run handle (sail_try_step_dispatch step_no exit_wait)
      (s, b) step middle before /\
    trace = before ++ after /\
    obs = observe_sail_macro_outcome initial exit_wait waiting step.

(** Any legacy macro run contains a run of the actual generated prefix ending
    in the typed ST.Step. This is the proof observation witness; status comes
    from ST.Step and does not depend on the minstret increment gate. *)
Theorem sail_macro_step_has_outcome_observation {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait tick
    (initial : ST.HartState) s b waiting s' b' trace :
  sail_macro_step handle step_no exit_wait tick s b waiting s' b' trace ->
  ST.register_lookup (ST.R_HartState ST.hart_state) s = initial ->
  exists obs, sail_macro_observation handle step_no exit_wait initial s b waiting trace obs.
Proof.
  intros Hmacro Hinitial.
  destruct (sail_macro_step_dispatch_from_run handle step_no exit_wait tick
      s b waiting s' b' trace Hmacro)
    as (step & middle & before & after & Hprefix & Htrace).
  exists (observe_sail_macro_outcome initial exit_wait waiting step).
  split; [exact Hinitial|].
  exists step, middle, before, after. repeat split; try assumption; reflexivity.
Qed.

(** Determinism of the extracted prefix proves that the constructor-class,
    retirement bit, optional WFI phase, and cause are unique for a fixed macro
    input and initial HartState, even if minstret_increment is false. *)
Theorem sail_macro_observation_unique {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait tick
    (initial : ST.HartState) s b
    waiting1 s1 b1 tr1 waiting2 s2 b2 tr2 :
  sail_macro_step handle step_no exit_wait tick s b waiting1 s1 b1 tr1 ->
  sail_macro_step handle step_no exit_wait tick s b waiting2 s2 b2 tr2 ->
  forall obs1 obs2,
    sail_macro_observation handle step_no exit_wait initial s b waiting1 tr1 obs1 ->
    sail_macro_observation handle step_no exit_wait initial s b waiting2 tr2 obs2 ->
    obs1 = obs2.
Proof.
  intros Hrun1 Hrun2 obs1 obs2 Hobs1 Hobs2.
  unfold sail_macro_observation in Hobs1, Hobs2.
  destruct Hobs1 as [_ (step1 & middle1 & before1 & after1 & Hprefix1 & _ & Hobs1)].
  destruct Hobs2 as [_ (step2 & middle2 & before2 & after2 & Hprefix2 & _ & Hobs2)].
  destruct (sail_macro_step_deterministic handle step_no exit_wait tick
      s b waiting1 s1 b1 tr1 waiting2 s2 b2 tr2 Hrun1 Hrun2)
    as [Hwaiting _].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix1 Hprefix2)
    as [Hstep _].
  subst step2. subst waiting2. subst obs1. subst obs2.
  reflexivity.
Qed.
