(** * Slot 16 event safety for the scalar clock suffix *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailScalarPhysicalBus ClockBridge PCBridge
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Ltac unfold_clock :=
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.and_boolM
       ST.returnM ST.Defs.returnm ST.Defs.read_reg ST.Defs.write_reg].

Local Lemma scalar_pmp_slot16_clock_run fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.tick_clock tt)
    s tt (tick_clock_state s) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold tick_clock_state, clock_gate, sail_mcountinhibit_reg, sail_priv_reg.
  destruct (@eq_vec 1 (Sail._get_Counterin_CY (ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s))
    ('b"0")) eqn:HC;
  destruct (@eq_vec 1 (Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    ('b"0")) eqn:HF.
  all: eexists; split;
    [eapply run_sail_sound with (fuel := 16%nat);
      unfold Sail.tick_clock, Sail.clint_tick_clock, Sail.should_inc_mcycle;
      unfold_clock; rewrite ?HC; unfold_clock; rewrite ?HF; unfold_clock;
      rewrite ?ClockBridge.add_one;
      try solve [reflexivity];
      unfold sail_mcycle_reg, sail_mtime_reg in *;
      rewrite (register_lookup_set_other (ST.R_bitvector_64 ST.mcycle)
        (ST.R_bitvector_64 ST.mtime)) by reflexivity; reflexivity
    |repeat constructor].
Qed.

Theorem sail_scalar_tick_clock_slot16_safe_trace board s mem result final trace :
  sail_run (sail_scalar_physical_effects board) (Sail.tick_clock tt) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro Hrun.
  destruct (scalar_pmp_slot16_clock_run reject_effects s) as (expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.

Theorem sail_scalar_macro_append_clock_slot16_safe board step_no exit_wait
    s mem waiting stepped stepped_mem try_trace final final_mem trace :
  sail_run (sail_scalar_physical_effects board) (Sail.try_step step_no exit_wait)
    (s, mem) waiting (stepped, stepped_mem) try_trace ->
  Forall scalar_pmp_slot16_event_safe try_trace ->
  sail_macro_step (sail_scalar_physical_effects board) step_no exit_wait (fun _ => true)
    s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hstep Hsafe_step Hrun.
  destruct (scalar_pmp_slot16_clock_run reject_effects stepped) as (clock_trace & Hclock & Hsafe_clock).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board stepped_mem _ _ _ _ _ _ Hclock) as Hphysical.
  assert (Hexact : sail_macro_step (sail_scalar_physical_effects board)
      step_no exit_wait (fun _ => true) s mem waiting
      (tick_clock_state stepped) stepped_mem (try_trace ++ (clock_trace ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep|].
    cbn beta. eapply sail_run_bind; [exact Hphysical|constructor]. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hexact)
    as (_ & _ & _ & ->).
  repeat (apply Forall_app; split); try assumption. constructor.
Qed.
