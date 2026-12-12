(** Append two typed exact-board RAM outcome schedules at their shared
    intermediate Sail state. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus RamWriteAdapter ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.

Section RamOutcomeAppend.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

(** The last Sail register state named by a boundary list; the empty list
    leaves the initial state as the endpoint. *)
Fixpoint scalar_ram_outcome_last_state (initial : ST.regstate)
    (boundaries : list (bool * ST.regstate * SailPhysicalMemory * list SailEvent))
    : ST.regstate :=
  match boundaries with
  | [] => initial
  | (_, state, _, _) :: rest => scalar_ram_outcome_last_state state rest
  end.

Lemma scalar_exact_board_ram_outcome_schedule_append
    sys h s inputs boundaries observations sysmid hmid
    tail_inputs tail_boundaries tail_observations sysf hf :
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s inputs boundaries observations sysmid hmid ->
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sysmid hmid (scalar_ram_outcome_last_state s boundaries)
    tail_inputs tail_boundaries tail_observations sysf hf ->
  scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
    sys h s (inputs ++ tail_inputs) (boundaries ++ tail_boundaries)
    (observations ++ tail_observations) sysf hf.
Proof.
  intros Hprefix Htail.
  revert tail_inputs tail_boundaries tail_observations sysf hf Htail.
  induction Hprefix as
    [sys h s
    | sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysmid hmid Hrun Hround Hrest IH];
    intros tail_inputs tail_boundaries tail_observations sysf hf Htail.
  - simpl in Htail. exact Htail.
  - simpl.
    eapply ScalarRamOutcomeScheduleNext; [exact Hrun|exact Hround|].
    apply IH.
    exact Htail.
Qed.

End RamOutcomeAppend.
