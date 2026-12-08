(** * Threading the slot 16 guard through certified scalar rounds *)
From Stdlib Require Import List.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism MacroSchedule
  SailScalarPhysicalBus ScalarAccessBoardInitialBare ScalarAccessPmpSlot16
  ScalarAccessBoardExactPma ScalarAccessPmpSlot16Trace.

Definition scalar_pmp_slot16_round_safe ram_size i s mem : Prop :=
  forall waiting final final_mem trace,
    sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    Forall scalar_pmp_slot16_event_safe trace.

Lemma scalar_pmp_slot16_round_safe_from_run ram_size i s mem waiting final final_mem trace :
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros Hrun Hsafe w sf mf actual Hactual.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (_ & _ & _ & ->).
  exact Hsafe.
Qed.

Theorem scalar_exact_board_schedule_with_slot16_round_certificates ram_size admissible
    s mem inputs boundaries sf memf :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  sail_macro_schedule effects
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe ram_size i st m)
    s mem inputs boundaries sf memf ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_macro_schedule effects admissible s mem inputs boundaries sf memf /\
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries /\
  scalar_pmp_slot16_not_tor_locked sf.
Proof.
  cbn zeta.
  induction 1 as [s mem | s mem i waiting si mi trace inputs boundaries sf mf Hadmit Hrun Hrest IH].
  - intro Hslot. repeat split; constructor || assumption.
  - intro Hslot.
    destruct (Hadmit Hslot) as (Hinput & Hcertificate).
    pose proof (Hcertificate _ _ _ _ Hrun) as Hsafe.
    assert (Hnext : scalar_pmp_slot16_not_tor_locked si).
    { unfold sail_macro_step in Hrun.
      exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Hsafe Hslot). }
    destruct (IH Hnext) as (Hschedule & Htail & Hfinal).
    split.
    + econstructor; eassumption.
    + split; [constructor; assumption | exact Hfinal].
Qed.

Corollary scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    ram_size admissible mem inputs boundaries sf memf :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let reset := scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size) in
  sail_macro_schedule effects
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe ram_size i st m)
    reset mem inputs boundaries sf memf ->
  sail_macro_schedule effects admissible reset mem inputs boundaries sf memf /\
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries /\
  scalar_pmp_slot16_not_tor_locked sf.
Proof.
  cbn zeta.
  intro Hschedule.
  eapply scalar_exact_board_schedule_with_slot16_round_certificates.
  - exact Hschedule.
  - apply scalar_pmp_slot16_not_tor_locked_exact_board_reset.
Qed.
