(** * The concrete reset TOR execution commits the trap PC and preserves retirement count *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule SailScheduleDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs PCBridge ClockBridge
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetchOnlyReplay
  ScalarAccessExactBoardPmpTorReplayPhases ScalarAccessExactBoardPmpTorPreludePhases
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorSchedule
  ScalarAccessExactBoardResetPmpTorUserDenial ScalarAccessExactBoardResetPmpTorCompleteReplay
  ScalarAccessExactBoardResetPmpTorCanonicalReplay.

Import ListNotations.
Open Scope Z_scope.

Section TorTrapObservations.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_pmp_tor_image.
Local Notation handle := ScalarAccessBoardExactPmaFetchOnlyReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Notation input := (fun n => sail_board_macro_input 0x80000000 sys0 n false).
Local Notation inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Local Opaque scalar_reset_pmp_tor_image scalar_board_reset_sys scalar_board_reset_sail_state
  scalar_configure_exact_board_pma sail_scalar_physical_effects sail_rva20s64_board_config
  scalar_exact_board_tor_replay_input.

Theorem scalar_exact_board_reset_pmp_tor_trap_observations :
  exists boundaries trapped user user_trace,
    scalar_exact_board_tor_complete_execution disk sectors ram inputs boundaries trapped /\
    nth_error boundaries 4%nat = Some (false, user, mem0, user_trace) /\
    sail_pc trapped = Z_to_bv 64 0 /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user.
Proof.
  destruct scalar_reset_pmp_tor_image_fetches as (Hu & Ha & Hc & He & Hr & Hd).
  destruct (scalar_exact_board_reset_pmp_tor_user_denial_observations ram disk sectors
    (input 1) (input 2) (input 3) (input 4) (input 5)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hu Ha Hc He Hr Hd)
    as (after_u & after_a & after_c & machine & user & trapped & tu & tr & td &
      HrunU & _ & _ & (_ & ta & HrunA) & (_ & tc & HrunC) & (_ & te & HrunE) &
      _ & HrunR & _ & _ & _ & HrunD & Hpc & Hcount).
  set (actual := [(false, after_u, mem0, tu); (false, after_a, mem0, ta);
    (false, after_c, mem0, tc); (false, machine, mem0, te);
    (false, user, mem0, tr); (false, trapped, mem0, td)]).
  assert (Hactual : sail_macro_schedule handle (fun _ _ _ => True) s0 mem0 inputs actual trapped mem0).
  { cbn [scalar_reset_pmp_tor_inputs map]. unfold actual.
    econstructor; [exact I|exact HrunU|].
    econstructor; [exact I|exact HrunA|].
    econstructor; [exact I|exact HrunC|].
    econstructor; [exact I|exact HrunE|].
    econstructor; [exact I|exact HrunR|].
    econstructor; [exact I|exact HrunD|constructor]. }
  destruct (scalar_exact_board_reset_pmp_tor_complete_replay disk sectors)
    as (boundaries & finished & Hcomplete).
  pose proof Hcomplete as (sysf & hf & observations & Hschedule & _).
  destruct (sail_macro_schedule_deterministic handle (fun _ _ _ => True)
    (scalar_exact_board_tor_replay_input ram disk sectors) s0 mem0 inputs
    actual trapped mem0 boundaries finished mem0 Hactual Hschedule) as (Hbounds & Htrapped & _).
  subst boundaries finished.
  exists actual, trapped, user, tr.
  exact (conj Hcomplete (conj eq_refl (conj Hpc Hcount))).
Qed.
End TorTrapObservations.
