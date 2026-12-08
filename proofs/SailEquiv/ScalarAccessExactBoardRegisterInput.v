(** * Read the canonical clock input off the related Sail registers *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge SailIrqUpdate MacroSchedule
  SigEquiv ClintEquiv_Profile SailBoardInputs SailPhysicalBus SailScalarPhysicalBus
  SailRun RamWriteAdapter ScheduledOutcomeUniqueness
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaClockedSourceSchedule.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_register_input (s : ST.regstate) step_no : macro_input :=
  let clock := ST.register_lookup sail_mtime_reg s in
  let compare := ST.register_lookup r_mtimecmp s in
  let sig r := bv_bit (ST.register_lookup (ST.R_bitvector_1 r) s) 0 in
  {| input_irqs := mkIrqLinesWithSSIP
       (bv_bit (ST.register_lookup r_msip s) 0 || sig ST.sig_msip)
       (bool_decide (bv_unsigned compare <= bv_unsigned clock))
       (sig ST.sig_meip) (sig ST.sig_seip) (sig ST.sig_ssip);
     input_mtime := clock;
     input_step_no := step_no;
     input_exit_wait := false;
     input_tick := fun _ => true |}.

Local Lemma scalar_read_signal b : bv_bit (bool_to_bv 1 b) 0 = b.
Proof. destruct b; reflexivity. Qed.

Local Lemma scalar_read_msip b : bv_bit (bool_to_bv 32 b) 0 = b.
Proof. destruct b; reflexivity. Qed.

Theorem scalar_exact_board_input_agrees_with_registers ram_size sys s step_no :
  R_sail_board_devices sys s ->
  scalar_exact_board_register_input s step_no = sail_board_macro_input ram_size sys step_no false.
Proof.
  intros [[Hmsip Hcompare Hclock] (Hsig_msip & Hmeip & Hseip & Hssip)].
  unfold scalar_exact_board_register_input. cbv zeta.
  rewrite Hmsip, Hcompare, Hclock, Hsig_msip, Hmeip, Hseip, Hssip.
  rewrite scalar_read_msip, !scalar_read_signal.
  reflexivity.
Qed.

Definition scalar_board_run_inputs_agree (a b : macro_input) : Prop :=
  input_step_no a = input_step_no b /\ input_exit_wait a = input_exit_wait b /\
  input_tick a = input_tick b.

Lemma sail_schedule_outcomes_with_agreeing_run_inputs {B}
    (handle : effect_handler_on (ST.regstate * B)) s mem inputs rounds labels other :
  sail_schedule_outcomes handle s mem inputs rounds labels ->
  Forall2 scalar_board_run_inputs_agree inputs other ->
  sail_schedule_outcomes handle s mem other rounds labels.
Proof.
  intro Hlabels. revert other.
  induction Hlabels as [s mem |
    s mem i waiting si mi trace inputs rounds label labels Hrun Hlabel Hrest IH];
    intros other Hinputs.
  - inversion Hinputs. constructor.
  - inversion Hinputs as [|i0 j inputs0 tail [Hstep [Hexit Htick]] Htail]; subst.
    econstructor.
    + now rewrite <- Hstep, <- Hexit, <- Htick.
    + now rewrite <- Hstep, <- Hexit.
    + now apply IH.
Qed.

Section RegisterCase.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_clocked_case_from_registers
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem :
  covered i s mem ->
  i = scalar_exact_board_register_input s (input_step_no i) ->
  scalar_exact_board_clocked_replay_input initial_ram disk sectors covered i s mem.
Proof.
  intros Hcase Hread. split; [exact Hcase|].
  intros state (([_ [_ Hexact]] & _) & _).
  transitivity (scalar_exact_board_register_input s (input_step_no i)); [exact Hread|].
  apply scalar_exact_board_input_agrees_with_registers.
  exact (scalar_exact_boundary_devices _ _ _ _ Hexact).
Qed.

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_register_schedule_is_clocked
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs rounds sf mf :
  sail_macro_schedule handle
    (fun i r m => covered i r m /\ i = scalar_exact_board_register_input r (input_step_no i))
    s mem inputs rounds sf mf ->
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem inputs rounds sf mf.
Proof.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Hcase Hread] Hrun Hrest IH].
  - constructor.
  - econstructor; [|exact Hrun|exact IH].
    exact (scalar_exact_board_clocked_case_from_registers covered i s mem Hcase Hread).
Qed.

Fixpoint scalar_exact_board_sample_schedule (s : ST.regstate)
    (inputs : list macro_input)
    (rounds : list (bool * ST.regstate * SailPhysicalMemory * list SailEvent))
    : list macro_input :=
  match inputs, rounds with
  | i :: tail, (_, next, _, _) :: rest =>
      scalar_exact_board_register_input s (input_step_no i) ::
      scalar_exact_board_sample_schedule next tail rest
  | _, _ => []
  end.

Theorem scalar_exact_board_sample_schedule_correct
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs rounds sf mf :
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      covered (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  let canonical := scalar_exact_board_sample_schedule s inputs rounds in
  Forall2 scalar_board_run_inputs_agree canonical inputs /\
  sail_macro_schedule handle
    (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
    s mem canonical rounds sf mf.
Proof.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Hexit [Htick Hcase]] Hrun Hrest IH].
  - split; constructor.
  - cbn [scalar_exact_board_sample_schedule].
    destruct IH as (Hsteps & Htail).
    split.
    + constructor; [|exact Hsteps]. split; [reflexivity|].
      split; [exact (eq_sym Hexit)|exact (eq_sym Htick)].
    + econstructor; [| |exact Htail].
      * apply scalar_exact_board_clocked_case_from_registers; [exact Hcase|reflexivity].
      * rewrite Hexit, Htick in Hrun. exact Hrun.
Qed.

Theorem scalar_exact_board_schedule_samples_register_inputs
    (covered : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs rounds sf mf :
  sail_macro_schedule handle
    (fun i r m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      covered (scalar_exact_board_register_input r (input_step_no i)) r m)
    s mem inputs rounds sf mf ->
  exists canonical,
    Forall2 scalar_board_run_inputs_agree canonical inputs /\
    sail_macro_schedule handle
      (scalar_exact_board_clocked_replay_input initial_ram disk sectors covered)
      s mem canonical rounds sf mf.
Proof.
  intro Hrun. exists (scalar_exact_board_sample_schedule s inputs rounds).
  exact (scalar_exact_board_sample_schedule_correct covered s mem inputs rounds sf mf Hrun).
Qed.

End RegisterCase.
