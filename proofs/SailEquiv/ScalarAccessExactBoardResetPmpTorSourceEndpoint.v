(** * The source and Sail trap PCs of the same concrete reset TOR execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule SailScheduleDeterminism
  ScheduledOutcomeUniqueness SeqMacroOutcome PCBridge ClockBridge HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessBoardExactPmaFetchOnlyEndpoint
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorCompleteReplay
  ScalarAccessExactBoardResetPmpTorTypedSchedule
  ScalarAccessExactBoardResetPmpTorTrapObservations.

Import ListNotations.
Open Scope Z_scope.

Section TorSourceEndpoint.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma scalar_exact_board_tor_replay_input.

Theorem scalar_exact_board_reset_pmp_tor_source_endpoint :
  exists boundaries trapped user user_trace sysf hf observations,
    scalar_exact_board_tor_complete_execution disk sectors ram inputs boundaries trapped /\
    nth_error boundaries 4%nat = Some (false, user, mem0, user_trace) /\
    scalar_exact_board_source_labelled_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    map (fun round => macro_boundary_outcome (fst round)) observations = scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = []) observations /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf trapped /\
    sys_ram sysf = ram /\
    hart_pc hf = Z_to_bv 64 0 /\
    sail_pc trapped = Z_to_bv 64 0 /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_trap_observations disk sectors)
    as (boundaries & trapped & user & user_trace & Hcomplete & Hfifth & Hpc & Hcount).
  pose proof Hcomplete as (sys_old & h_old & observations_old & Hschedule & Houtcomes & _ & Hlabels & _).
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors) as (fetch_boundaries & fetch_trap & Hfetch).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_tor_fetch_only_input
    (scalar_exact_board_tor_replay_input ram disk sectors) s0 mem0 inputs
    fetch_boundaries fetch_trap mem0 boundaries trapped mem0 Hfetch Hschedule)
    as (Hbounds & Hend & _).
  subst fetch_boundaries fetch_trap.
  destruct (scalar_exact_board_replay_fetch_only_endpoint_from_reset ram disk sectors
    scalar_exact_board_tor_fetch_only_input inputs boundaries trapped mem0
    (scalar_exact_board_tor_fetch_only_matcher ram disk sectors) Hfetch)
    as (sysf & hf & observations & Hsource & Hobserved & Hempty & Hboundary & Hmem).
  pose proof (sail_schedule_outcomes_unique handle s0 mem0 inputs boundaries _ _ Hobserved Houtcomes) as Hsame.
  rewrite Hlabels in Hsame.
  pose proof (f_equal sail_main_ram Hmem) as Hram.
  change (ram = sys_ram sysf) in Hram.
  pose proof (R_hart_pc hf trapped (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hsourcepc.
  exists boundaries, trapped, user, user_trace, sysf, hf, observations.
  exact (conj Hcomplete (conj Hfifth (conj Hsource (conj Hsame (conj Hempty
    (conj Hboundary (conj (eq_sym Hram) (conj (eq_trans Hsourcepc Hpc) (conj Hpc Hcount))))))))).
Qed.
End TorSourceEndpoint.
