(** * Machine PMM is disabled at every framed macro-schedule input *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPointerMask ScalarAccessBoardMachinePmmLegalize.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_machine_pmm_schedule_input
    i s (_ : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\ scalar_pmm_disabled s PrivM.

Section MachinePmmSchedule.
Context `{FloatOps}.

Theorem scalar_board_control_framed_machine_pmm_schedule
    board step_no sys h s sys' h' s' :
  scalar_board_control_framed_macro_chain board step_no sys h s sys' h' s' ->
  scalar_pmm_disabled s PrivM ->
  exists inputs boundaries,
    sail_macro_schedule (sail_scalar_physical_effects board)
      scalar_board_machine_pmm_schedule_input
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      inputs boundaries s' (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
Proof.
  intro Hchain.
  induction Hchain as
    [step_no sys h s | step_no sys h s sys1 h1 s1 sys2 h2 s2 Hhead Hframe Htail IH];
    intro Hdisabled.
  - exists [], []. constructor.
  - destruct (IH (scalar_board_machine_pmm_disabled_of_controls s s1 Hframe Hdisabled))
      as (inputs & boundaries & Htail_schedule).
    destruct Hhead as [_ (waiting & trace & Hrun) _].
    set (input := {| input_irqs := derive_irqs board sys 0;
      input_mtime := clint_mtime (sys_clint sys); input_step_no := step_no;
      input_exit_wait := false; input_tick := fun _ => true |}).
    exists (input :: inputs),
      ((waiting, s1, mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1), trace) :: boundaries).
    eapply SailScheduleNext; [|exact Hrun|exact Htail_schedule].
    exact (conj eq_refl (conj (fun _ => eq_refl) Hdisabled)).
Qed.

Corollary scalar_exact_board_control_framed_reset_machine_pmm_schedule
    ram_size initial_ram disk sectors step_no sys' h' s' :
  let board := sail_rva20s64_board_config ram_size in
  let sys := scalar_board_reset_sys ram_size initial_ram disk sectors in
  let s := scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size) in
  scalar_board_control_framed_macro_chain board step_no sys scalar_board_reset_hart s sys' h' s' ->
  exists inputs boundaries,
    sail_macro_schedule (sail_scalar_physical_effects board)
      scalar_board_machine_pmm_schedule_input
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      inputs boundaries s' (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
Proof.
  intros board sys s Hchain.
  apply (scalar_board_control_framed_machine_pmm_schedule
    board step_no sys scalar_board_reset_hart s sys' h' s' Hchain).
  exact (scalar_exact_board_reset_machine_pmm_disabled ram_size).
Qed.

End MachinePmmSchedule.
