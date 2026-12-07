(** * A synchronous observed trap starts with an active hart *)
From Stdlib Require Import ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake.

Open Scope Z_scope.

Theorem scalar_exact_board_observation_except_wfi_starts_active `{FloatOps}
    ram_size sys h s step_no waiting final final_mem trace outcome :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome ->
  outcome <> HWfiIdle ->
  outcome <> HWfiWake ->
  hart_wait h = false.
Proof.
  intros board handle mem Hboundary Hactual Hobserve Hnot_idle Hnot_wake.
  destruct (hart_wait h) eqn:Hwait; [|reflexivity].
  exfalso.
  assert (Hsame_outcome : forall other_waiting other_final other_mem other_trace other_outcome,
    sail_macro_step handle step_no false (fun _ => true)
      s mem other_waiting other_final other_mem other_trace ->
    sail_macro_observes_hart_outcome handle step_no false s mem other_waiting other_trace other_outcome ->
    outcome = other_outcome).
  { intros other_waiting other_final other_mem other_trace other_outcome Hother Hother_observe.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hother)
      as (Hwaiting & Hfinal & Hmem & Htrace).
    subst other_waiting other_final other_mem other_trace.
    exact (sail_macro_hart_outcome_unique handle step_no false (fun _ => true)
      s mem waiting final final_mem trace outcome other_outcome Hactual Hobserve Hother_observe). }
  destruct (decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Z_to_bv 64 0)) as [Hquiet|Hpending].
  - destruct (scalar_exact_board_wfi_idle_macro ram_size sys h s step_no Hboundary Hwait Hquiet)
      as (idle_trace & _ & Hidle & Hidle_observe & _).
    exact (Hnot_idle (Hsame_outcome _ _ _ _ _ Hidle Hidle_observe)).
  - destruct (scalar_exact_board_wfi_wake_macro ram_size sys h s step_no Hboundary Hwait Hpending)
      as (wake_trace & _ & Hwake & Hwake_observe & _).
    exact (Hnot_wake (Hsame_outcome _ _ _ _ _ Hwake Hwake_observe)).
Qed.

Theorem scalar_exact_board_synchronous_trap_starts_active `{FloatOps}
    ram_size sys h s step_no waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  hart_wait h = false.
Proof.
  intros board handle mem Hboundary Hactual Hobserve.
  eapply scalar_exact_board_observation_except_wfi_starts_active; try eassumption; discriminate.
Qed.
