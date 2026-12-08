(** * Recover a canonical board input from the sampled clock and IRQ lines *)
From Stdlib Require Import ZArith Logic.FunctionalExtensionality.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  SailBoardInputs ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaClockedSourceSchedule.

Open Scope Z_scope.

Section SampledClock.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Lemma scalar_exact_board_clocked_input_from_sample i state s mem :
  boundary state s mem ->
  input_exit_wait i = false ->
  macro_clock_inputs_agree i s ->
  input_irqs i = derive_irqs board (fst state) 0 ->
  i = sail_board_macro_input 0x80000000 (fst state) (input_step_no i) false.
Proof.
  intros (([_ [_ Hexact]] & _) & _) Hexit (Htick & Htime) Hirqs.
  pose proof (proj2 (sail_board_samples_current_time 0x80000000 (fst state)
    (input_step_no i) false s (scalar_exact_boundary_devices _ _ _ _ Hexact))) as Hcanonical.
  assert (Hpolicy : input_tick i = (fun _ => true)).
  { apply functional_extensionality. exact Htick. }
  destruct i as [irqs now step_no exit tick].
  cbn in Hexit, Htime, Hpolicy, Hirqs, Hcanonical |- *.
  rewrite Hirqs, Hexit, Hpolicy, Htime.
  unfold sail_board_macro_input in Hcanonical |- *.
  now rewrite Hcanonical.
Qed.

Lemma scalar_exact_board_clocked_case_from_sample
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem :
  covered i s mem ->
  input_exit_wait i = false ->
  macro_clock_inputs_agree i s ->
  (forall state, boundary state s mem -> input_irqs i = derive_irqs board (fst state) 0) ->
  scalar_exact_board_clocked_replay_input initial_ram disk sectors covered i s mem.
Proof.
  intros Hcase Hexit Hclock Hirqs. split; [exact Hcase|].
  intros state Hboundary.
  exact (scalar_exact_board_clocked_input_from_sample i state s mem Hboundary Hexit Hclock
    (Hirqs state Hboundary)).
Qed.
End SampledClock.
