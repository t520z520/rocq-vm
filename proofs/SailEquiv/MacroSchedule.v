From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  RamWriteAdapter BareRamRefinement.

Import ListNotations.

(* A finite schedule fixes external inputs for each architectural step but
   does not hold time, interrupt lines, or the tick policy fixed over the run. *)
Record macro_input := {
  input_irqs : IrqLines;
  input_mtime : word64;
  input_step_no : Z;
  input_exit_wait : bool;
  input_tick : bool -> bool;
}.

Section Schedule.
  Context `{FloatOps} {B : Type}.
  Context (cfg : PlatformConfig) (bus : BusSlaveRel B)
    (handle : effect_handler_on (ST.regstate * B)).
  Context (related : HartState -> ST.regstate -> B -> Prop).
  Context (observe : macro_input -> HartState -> bool -> ST.regstate -> B -> list SailEvent -> Prop).

  (* Keeping the observation at each boundary avoids deriving equality of
     raw bus traces or erasing different clock policies. *)
  Definition sail_boundary := (bool * ST.regstate * B * list SailEvent)%type.

  Inductive sail_macro_schedule :
    ST.regstate -> B -> list macro_input -> list sail_boundary -> ST.regstate -> B -> Prop :=
  | SailScheduleDone s b : sail_macro_schedule s b [] [] s b
  | SailScheduleNext s b i w si bi tr inputs boundaries sf bf :
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s b w si bi tr ->
      sail_macro_schedule si bi inputs boundaries sf bf ->
      sail_macro_schedule s b (i :: inputs) ((w, si, bi, tr) :: boundaries) sf bf.

  Inductive hart_realizes_schedule :
    HartState -> B -> list macro_input -> list sail_boundary -> HartState -> B -> Prop :=
  | HartScheduleDone h b : hart_realizes_schedule h b [] [] h b
  | HartScheduleNext h b i ts hi w si bi tr inputs boundaries hf bf :
      paired_steps cfg (input_irqs i) (input_mtime i) bus h b ts hi bi ->
      hart_sbuf hi = [] ->
      related hi si bi ->
      observe i hi w si bi tr ->
      hart_realizes_schedule hi bi inputs boundaries hf bf ->
      hart_realizes_schedule h b (i :: inputs) ((w, si, bi, tr) :: boundaries) hf bf.

  (* To instantiate this theorem, prove a matching macro for each related
     boundary reached by a successful Sail step.  This is the one-step
     simulation obligation, not a consequence of the scheduling layer. *)
  Theorem realize_sail_schedule
      (match_macro : forall h s b i,
        related h s b ->
        (exists w s' b' tr,
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w s' b' tr) ->
        exists ts h' w s' b' tr,
          hart_seq_macro_step cfg (input_irqs i) (input_mtime i) bus h b ts h' b' /\
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w s' b' tr /\
          related h' s' b' /\ observe i h' w s' b' tr)
      s b inputs boundaries sf bf :
    sail_macro_schedule s b inputs boundaries sf bf ->
    forall h, related h s b ->
      exists hf, hart_realizes_schedule h b inputs boundaries hf bf /\ related hf sf bf.
  Proof.
    induction 1 as [s b | s b i w si bi tr inputs boundaries sf bf Hstep Hrest IH];
      intros h Hrel.
    - exists h. split; [constructor | exact Hrel].
    - assert (Hsuccessful : exists w' s' b' tr',
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w' s' b' tr').
      { exists w, si, bi, tr. exact Hstep. }
      destruct (realize_sail_macro_outcome cfg (input_irqs i) (input_mtime i) bus
        handle (input_step_no i) (input_exit_wait i) (input_tick i) h s b
        (fun h' w' s' b' tr' => related h' s' b' /\ observe i h' w' s' b' tr')
        (match_macro h s b i Hrel Hsuccessful) w si bi tr Hstep)
        as (ts & hi & Hmicro & Hempty & Hrel' & Hobs).
      destruct (IH hi Hrel') as (hf & Hhart & Hfinal).
      exists hf. split; [econstructor; eassumption | exact Hfinal].
  Qed.
End Schedule.
