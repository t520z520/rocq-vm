(** * A certified labelled schedule for the concrete reset TOR image *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  DirectRelaxedBoard SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SailBoardInputs SeqMacroOutcome HartStateEquiv ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessBoardExactPmaObservedEpcWrite ScalarAccessBoardExactPmaObservedXret
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessEpcWrite CsrComposition CsrEquiv_DecodeMscratch
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardMepcCsrrwCertificate ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase ScalarAccessExactBoardResetAuipc
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludePath
  ScalarAccessExactBoardPmpTorPreludeCertificate
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorUserDenial
  ScalarAccessExactBoardPmpTorReplayPhases.

Import ListNotations.
Open Scope Z_scope.

Section TorLabelled.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Definition ram := scalar_reset_pmp_tor_image.
Local Notation board := ScalarAccessBoardExactPmaCertifiedMatcherReplay.board.
Local Notation handle := ScalarAccessBoardExactPmaCertifiedMatcherReplay.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaCertifiedMatcherReplay.board_memory.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Definition input step_no := sail_board_macro_input 0x80000000 sys0 step_no false.

Definition scalar_reset_pmp_tor_inputs := map input [0; 1; 2; 3; 4; 5].

Theorem scalar_exact_board_reset_pmp_tor_certified_schedule :
  exists boundaries trapped,
    sail_macro_schedule handle
      (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
        scalar_exact_board_tor_replay_input ram disk sectors i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
      s0 mem0 scalar_reset_pmp_tor_inputs boundaries trapped mem0.
Proof.
  destruct scalar_reset_pmp_tor_image_fetches as (Hu & Ha & Hc & He & Hr & Hd).
  destruct (scalar_exact_board_reset_pmp_tor_user_denial ram disk sectors
    (input 1) (input 2) (input 3) (input 4) (input 5)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hu Ha Hc He Hr Hd)
    as (after_u & after_a & after_c & machine & user & trapped & tu & tr & td & Hru & Hol & Hus
      & (Hpa & ta & Hra) & (Hpc & tc & Hrc) & (Hpe & te & Hre) & Hpr & Hrr & Huser & Hpd & Hrd).
  exists [(false, after_u, mem0, tu); (false, after_a, mem0, ta);
    (false, after_c, mem0, tc); (false, machine, mem0, te);
    (false, user, mem0, tr); (false, trapped, mem0, td)], trapped.
  cbn [scalar_reset_pmp_tor_inputs map].
  econstructor; [|exact Hru|].
  { intro. split; [now right|exact Hus]. }
  econstructor; [|exact Hra|].
  { intro Hslot. exact (scalar_exact_board_tor_prelude_replay_certificate ram disk sectors
      TorPreludeAddress (input 1) after_u mem0 eq_refl eq_refl Hslot Hpa). }
  econstructor; [|exact Hrc|].
  { intro Hslot. exact (scalar_exact_board_tor_prelude_replay_certificate ram disk sectors
      TorPreludeConfig (input 2) after_a mem0 eq_refl eq_refl Hslot Hpc). }
  econstructor; [|exact Hre|].
  { intro Hslot. exact (scalar_exact_board_tor_prelude_replay_certificate ram disk sectors
      TorPreludeTarget (input 3) after_c mem0 eq_refl eq_refl Hslot Hpe). }
  econstructor; [|exact Hrr|].
  { intro. destruct (scalar_exact_board_mret_phases_supply_certificate _ _ _ Hpr) as (Hlabel & Hsafe).
    split; [left; now right|exact Hsafe]. }
  econstructor; [|exact Hrd|constructor].
  intro. destruct (scalar_exact_board_privilege_denied_pmp_phases_supply_certificate ram disk sectors
    (input 5) user mem0 eq_refl eq_refl Hpd) as (Hlabel & Hsafe).
  split; [left; left; now left|exact Hsafe].
Qed.

Local Lemma scalar_tor_replay_from_image_schedule image inputs boundaries trapped memf :
  let sys := scalar_board_reset_sys 0x80000000 image disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_tor_replay_input image disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s (board_memory sys) inputs boundaries trapped memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule image disk sectors sys h s
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s (board_memory sys) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    scalar_exact_board_machine_pmm_boundary image disk sectors sysf hf trapped /\
    memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked trapped.
Proof.
  exact (scalar_exact_board_replay_mmio_from_reset_with_certified_matcher image disk sectors
    (scalar_exact_board_tor_replay_input image disk sectors) inputs boundaries trapped memf
    (scalar_exact_board_tor_replay_matcher image disk sectors)).
Qed.

Theorem scalar_exact_board_reset_pmp_tor_labelled_replay :
  exists boundaries trapped sysf hf observations,
    scalar_exact_board_mmio_trace_schedule ram disk sectors sys0 scalar_board_reset_hart s0
      scalar_reset_pmp_tor_inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 mem0 scalar_reset_pmp_tor_inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary ram disk sectors sysf hf trapped /\
    mem0 = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked trapped.
Proof.
  destruct scalar_exact_board_reset_pmp_tor_certified_schedule as (boundaries & trapped & Hschedule).
  exists boundaries, trapped.
  exact (scalar_tor_replay_from_image_schedule ram scalar_reset_pmp_tor_inputs boundaries trapped mem0 Hschedule).
Qed.
End TorLabelled.
