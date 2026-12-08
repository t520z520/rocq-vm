(** * Slot 16 safety from a PMP configuration register trace frame *)
From Stdlib Require Import List.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro MacroSchedule
  SailScalarPhysicalBus RamWriteAdapter ScalarAccessBoardTraceRegisterFrame ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule.

Definition sail_event_preserves_pmp_configuration :=
  sail_event_preserves_register (ST.R_vector_64_bitvector_8 ST.pmpcfg_n).

Lemma scalar_pmp_configuration_frame_implies_slot16_event_safe event :
  sail_event_preserves_pmp_configuration event ->
  scalar_pmp_slot16_event_safe event.
Proof.
  destruct event as [kind effect answer].
  destruct effect;
    cbn [sail_event_preserves_pmp_configuration sail_event_preserves_register
      scalar_pmp_slot16_event_safe]; try (intros; exact I).
  destruct reg; cbn; try (intros; exact I).
  destruct r; cbn; try (intros; exact I).
  intros Hframe. exfalso. apply Hframe. reflexivity.
Qed.

Lemma scalar_pmp_configuration_frame_implies_slot16_trace_safe trace :
  Forall sail_event_preserves_pmp_configuration trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  induction 1; constructor; auto using scalar_pmp_configuration_frame_implies_slot16_event_safe.
Qed.

Corollary scalar_pmp_slot16_round_safe_from_configuration_frame
    ram_size i s mem waiting final final_mem trace :
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  Forall sail_event_preserves_pmp_configuration trace ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros Hrun Hframe.
  eapply scalar_pmp_slot16_round_safe_from_run; [exact Hrun|].
  now apply scalar_pmp_configuration_frame_implies_slot16_trace_safe.
Qed.
