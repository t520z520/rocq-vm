(** * Cold-reset TOR replay with exact outcomes and an empty MMIO projection *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness SailScheduleDeterminism
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardPmpTorFetchOnlyPhases ScalarAccessExactBoardPmpTorOutcomes
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorTypedSchedule.

Import ListNotations.
Open Scope Z_scope.

Section TorReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.

Local Lemma scalar_tor_fetch_only_replay_with_outcomes image inputs boundaries trapped
    admissible boundaries_typed trapped_typed outcomes :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input s (board_memory sys)
    inputs boundaries trapped (board_memory sys) ->
  sail_macro_schedule handle admissible s (board_memory sys)
    inputs boundaries_typed trapped_typed (board_memory sys) ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries_typed outcomes ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys h observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = outcomes /\
    Forall (fun round => snd round = []) observations /\
    sys_ram sysf = image.
Proof.
  intros sys h s Hfetch Htyped Hlabels.
  destruct (sail_macro_schedule_deterministic handle _ _ s (board_memory sys) inputs
    boundaries trapped (board_memory sys) boundaries_typed trapped_typed (board_memory sys)
    Hfetch Htyped) as (Hboundaries & _ & _).
  subst boundaries_typed.
  destruct (scalar_exact_board_replay_fetch_only_schedule_from_reset image disk sectors
    scalar_exact_board_tor_fetch_only_input inputs boundaries trapped (board_memory sys)
    (scalar_exact_board_tor_fetch_only_matcher image disk sectors) Hfetch)
    as (sysf & hf & observations & Hsource & Hobs & Hempty & Hmemory).
  exists sysf, hf, observations.
  split; [exact Hsource|]. split.
  - exact (sail_schedule_outcomes_unique handle s (board_memory sys) inputs boundaries _ _ Hobs Hlabels).
  - split; [exact Hempty|].
    pose proof (f_equal sail_main_ram Hmemory) as Hram.
    change (image = sys_ram sysf) in Hram.
    now symmetry.
Qed.

Theorem scalar_exact_board_reset_pmp_tor_no_mmio :
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule
      (scalar_board_reset_sys 0x80000000 scalar_reset_pmp_tor_image disk sectors)
      scalar_board_reset_hart observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations =
      [HRetired; HRetired; HRetired; HRetired; HRetired;
       HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x3a002073)] /\
    Forall (fun round => snd round = []) observations /\
    sys_ram sysf = scalar_reset_pmp_tor_image.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors)
    as (boundaries & trapped & Hfetch).
  destruct (scalar_exact_board_reset_pmp_tor_typed_schedule disk sectors)
    as (boundaries_typed & trapped_typed & Htyped & Hlabels).
  rewrite <- scalar_tor_denied_probe_tval.
  exact (scalar_tor_fetch_only_replay_with_outcomes scalar_reset_pmp_tor_image
    (scalar_reset_pmp_tor_inputs disk sectors) boundaries trapped _
    boundaries_typed trapped_typed scalar_reset_pmp_tor_expected_outcomes Hfetch Htyped Hlabels).
Qed.
End TorReplay.
