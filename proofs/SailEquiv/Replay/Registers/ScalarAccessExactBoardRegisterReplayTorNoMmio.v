(** * Synchronized cold-reset TOR execution with no MMIO and safe actual traces *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome SailScheduleDeterminism ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRegisterReplayFetchOnlyTrace
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorFetchOnlyPhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorFetchOnlySchedule ScalarAccessExactBoardResetPmpTorTypedSchedule ScalarAccessExactBoardResetPmpTorTypedSafeSchedule
  ScalarAccessExactBoardPmpTorOutcomes.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaFetchOnlyReplay.

Import ListNotations.
Open Scope Z_scope.

Section TorRegisterReplayNoMmio.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys0).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).
Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_reset_pmp_tor_synchronized_replay_no_mmio :
  exists rounds trapped sysf hf observations,
    scalar_exact_board_synchronized_register_schedule ram disk sectors
      (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 /\
    map (fun round => macro_boundary_outcome (fst round)) observations =
      scalar_reset_pmp_tor_expected_outcomes /\
    Forall (fun round => snd round = []) observations /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked trapped /\
    sys_ram sysf = ram.
Proof.
  destruct (scalar_exact_board_reset_pmp_tor_fetch_only_schedule disk sectors)
    as (rounds & trapped & Hrun).
  destruct (scalar_exact_board_reset_pmp_tor_typed_safe_schedule disk sectors)
    as (safe_rounds & safe_trapped & Hsafe_run & Hknown_labels & Hsafe & Hslot).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_tor_fetch_only_input
    (scalar_exact_board_tor_replay_input ram disk sectors)
    s0 mem0 inputs rounds trapped mem0 safe_rounds safe_trapped mem0 Hrun Hsafe_run)
    as (Hrounds & Htrapped & _).
  subst safe_rounds safe_trapped.
  destruct (scalar_exact_board_synchronized_fetch_only_schedule_from_reset ram disk sectors
    scalar_exact_board_tor_fetch_only_input inputs rounds trapped mem0
    (scalar_exact_board_tor_fetch_only_matcher ram disk sectors) Hrun)
    as ([sysf hf] & observations & Hsync & Hempty).
  destruct (scalar_exact_board_synchronized_register_schedule_projects ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 inputs rounds observations (sysf, hf) trapped mem0 Hsync)
    as (_ & Hactual_labels & _ & _ & Hmemory).
  pose proof (sail_schedule_outcomes_unique handle s0 mem0 inputs rounds _ _
    Hactual_labels Hknown_labels) as Hlabels.
  pose proof (f_equal sail_main_ram Hmemory) as Hram.
  change (ram = sys_ram sysf) in Hram.
  exists rounds, trapped, sysf, hf, observations.
  exact (conj Hsync (conj Hlabels (conj Hempty (conj Hsafe (conj Hslot (eq_sym Hram)))))).
Qed.
End TorRegisterReplayNoMmio.
