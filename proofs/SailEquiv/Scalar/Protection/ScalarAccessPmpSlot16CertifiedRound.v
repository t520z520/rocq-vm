(** * Apply a slot 16 certificate to an actual physical board round *)
From Stdlib Require Import List.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  SailScalarPhysicalBus ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Theorem scalar_pmp_slot16_certified_round_preserves_guard
    ram_size i s mem waiting final final_mem trace :
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  scalar_pmp_slot16_round_safe ram_size i s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros Hrun Hcertificate Hbefore.
  pose proof (Hcertificate _ _ _ _ Hrun) as Htrace.
  split; [exact Htrace|].
  unfold sail_macro_step in Hrun.
  exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Htrace Hbefore).
Qed.

Corollary scalar_pmp_slot16_certified_reset_round_preserves_guard
    ram_size i mem waiting final final_mem trace :
  let reset := scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size) in
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (input_step_no i) (input_exit_wait i) (input_tick i)
    reset mem waiting final final_mem trace ->
  scalar_pmp_slot16_round_safe ram_size i reset mem ->
  Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros reset Hrun Hcertificate.
  exact (scalar_pmp_slot16_certified_round_preserves_guard ram_size i reset mem
    waiting final final_mem trace Hrun Hcertificate
    (scalar_pmp_slot16_not_tor_locked_exact_board_reset ram_size)).
Qed.
