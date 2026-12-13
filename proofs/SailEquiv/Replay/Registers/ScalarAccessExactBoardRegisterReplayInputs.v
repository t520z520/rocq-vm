(** * Changing unused Sail input fields preserves register-sampled schedules *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SailScheduleDeterminism
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBoard.

Open Scope Z_scope.

Lemma sail_macro_schedule_with_agreeing_run_inputs {B}
    (handle : effect_handler_on (ST.regstate * B)) admitted replacement
    s mem inputs rounds sf mf other :
  (forall i j r m, scalar_board_run_inputs_agree i j -> admitted i r m -> replacement j r m) ->
  sail_macro_schedule handle admitted s mem inputs rounds sf mf ->
  Forall2 scalar_board_run_inputs_agree inputs other ->
  sail_macro_schedule handle replacement s mem other rounds sf mf.
Proof.
  intros Hadmit Hrun. revert other.
  induction Hrun as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf Hcase Hstep Hrest IH];
    intros other Hinputs.
  - inversion Hinputs. constructor.
  - inversion Hinputs as [|i0 j inputs0 tail Hagree Htail]; subst.
    pose proof (Hadmit i j s mem Hagree Hcase) as Hcase'.
    destruct Hagree as (Hstep_no & Hexit & Htick).
    econstructor.
    + exact Hcase'.
    + now rewrite <- Hstep_no, <- Hexit, <- Htick.
    + now apply IH.
Qed.

Section RegisterBoardInputs.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Notation admitted := (scalar_exact_board_register_board_replay_case initial_ram disk sectors).

Theorem scalar_exact_board_register_board_schedule_with_agreeing_run_inputs
    s mem inputs rounds sf mf other :
  sail_macro_schedule handle admitted s mem inputs rounds sf mf ->
  Forall2 scalar_board_run_inputs_agree inputs other ->
  sail_macro_schedule handle admitted s mem other rounds sf mf.
Proof.
  apply sail_macro_schedule_with_agreeing_run_inputs.
  intros i j r m (Hstep & Hexit & Htick).
  unfold scalar_exact_board_register_board_replay_case.
  now rewrite <- Hstep, <- Hexit, <- Htick.
Qed.

Corollary scalar_exact_board_register_board_schedule_deterministic
    s mem inputs rounds_a end_a mem_a other rounds_b end_b mem_b :
  sail_macro_schedule handle admitted s mem inputs rounds_a end_a mem_a ->
  sail_macro_schedule handle admitted s mem other rounds_b end_b mem_b ->
  Forall2 scalar_board_run_inputs_agree inputs other ->
  rounds_a = rounds_b /\ end_a = end_b /\ mem_a = mem_b.
Proof.
  intros Ha Hb Hinputs.
  pose proof (scalar_exact_board_register_board_schedule_with_agreeing_run_inputs
    s mem inputs rounds_a end_a mem_a other Ha Hinputs) as Ha'.
  eapply sail_macro_schedule_deterministic; eassumption.
Qed.
End RegisterBoardInputs.
