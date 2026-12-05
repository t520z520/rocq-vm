From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  RamWriteAdapter ClockBridge SailRunDeterminism.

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

(* One scheduler input supplies the forced WFI exit on both sides. *)
Definition input_hart_irqs (i : macro_input) : IrqLines :=
  with_wfi_exit (input_irqs i) (input_exit_wait i).

(* The handwritten macro includes one cycle-accounting boundary. The
   matching Sail schedule must request its external clock tick after
   both running and waiting outcomes. The hardware inhibit logic still
   decides whether that tick increments mcycle. *)
Definition macro_ticks_once (i : macro_input) : Prop :=
  forall waiting, input_tick i waiting = true.

Definition macro_clock_inputs_agree (i : macro_input) (s : ST.regstate) : Prop :=
  macro_ticks_once i /\
  input_mtime i = ST.register_lookup sail_mtime_reg s.

Section Schedule.
  Context `{FloatOps} {HB SB : Type}.
  Context (cfg : PlatformConfig) (bus : BusSlaveRel HB)
    (handle : effect_handler_on (ST.regstate * SB)).
  Context (advance_platform : macro_input -> HB -> HB -> Prop).
  Context (admissible : macro_input -> ST.regstate -> SB -> Prop).
  Context (related : HartState -> HB -> ST.regstate -> SB -> Prop).
  Context (observe : macro_input -> list BusTxn -> HartState -> HB ->
    bool -> ST.regstate -> SB -> list SailEvent -> Prop).

  (* Each side carries its own device state. For example, the VM stores
     CLINT state in its platform, while Sail stores it in registers. *)
  Definition sail_boundary := (bool * ST.regstate * SB * list SailEvent)%type.

  Inductive sail_macro_schedule :
    ST.regstate -> SB -> list macro_input -> list sail_boundary -> ST.regstate -> SB -> Prop :=
  | SailScheduleDone s b : sail_macro_schedule s b [] [] s b
  | SailScheduleNext s b i w si bi tr inputs boundaries sf bf :
      admissible i s b ->
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s b w si bi tr ->
      sail_macro_schedule si bi inputs boundaries sf bf ->
      sail_macro_schedule s b (i :: inputs) ((w, si, bi, tr) :: boundaries) sf bf.

  Inductive hart_realizes_schedule :
    HartState -> HB -> list macro_input -> list sail_boundary -> HartState -> HB -> Prop :=
  | HartScheduleDone h b : hart_realizes_schedule h b [] [] h b
  | HartScheduleNext h b i ts hi after_cpu hb w si bi tr inputs boundaries hf bf :
      paired_steps cfg (input_hart_irqs i) (input_mtime i) bus h b ts hi after_cpu ->
      advance_platform i after_cpu hb ->
      hart_sbuf hi = [] ->
      related hi hb si bi ->
      observe i ts hi hb w si bi tr ->
      hart_realizes_schedule hi hb inputs boundaries hf bf ->
      hart_realizes_schedule h b (i :: inputs) ((w, si, bi, tr) :: boundaries) hf bf.

  Theorem realize_sail_schedule
      (match_macro : forall h hb s b i,
        related h hb s b -> admissible i s b ->
        (exists w s' b' tr,
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w s' b' tr) ->
        exists ts h' after_cpu hb' w s' b' tr,
          hart_seq_macro_step cfg (input_hart_irqs i) (input_mtime i) bus h hb ts h' after_cpu /\
          advance_platform i after_cpu hb' /\
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w s' b' tr /\
          related h' hb' s' b' /\ observe i ts h' hb' w s' b' tr)
      s b inputs boundaries sf bf :
    sail_macro_schedule s b inputs boundaries sf bf ->
    forall h hb, related h hb s b ->
      exists hf hbf,
        hart_realizes_schedule h hb inputs boundaries hf hbf /\ related hf hbf sf bf.
  Proof.
    induction 1 as [s b | s b i w si bi tr inputs boundaries sf bf Hadmissible Hstep Hrest IH];
      intros h hb Hrel.
    - exists h, hb. split; [constructor | exact Hrel].
    - assert (Hsuccessful : exists w' s' b' tr',
          sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
            s b w' s' b' tr').
      { exists w, si, bi, tr. exact Hstep. }
      destruct (match_macro h hb s b i Hrel Hadmissible Hsuccessful)
        as (ts & hi & after_cpu & hb' & w' & s' & b' & tr' & Hmacro & Hplatform & Hmatching & Hrel' & Hobs).
      destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hmatching Hstep) as (-> & -> & -> & ->).
      destruct (hart_seq_macro_step_sound cfg (input_hart_irqs i) (input_mtime i) bus
        h hb ts hi after_cpu Hmacro) as [Hmicro Hempty].
      destruct (IH hi hb' Hrel') as (hf & hbf & Hhart & Hfinal).
      exists hf, hbf. split; [econstructor; eassumption | exact Hfinal].
  Qed.
End Schedule.
