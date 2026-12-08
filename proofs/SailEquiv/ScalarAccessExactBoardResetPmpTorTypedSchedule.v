(** * The exact architectural labels of the six-round reset TOR schedule *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs
  PCBridge BoundaryOutcomeAgreement ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpCsrWithMretReplay ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludePath
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorUserDenial
  ScalarAccessExactBoardPmpTorUserTail ScalarAccessExactBoardPmpTorReplayPhases
  ScalarAccessExactBoardPmpTorOutcomes ScalarAccessExactBoardResetPmpTorSchedule.

Import ListNotations.
Open Scope Z_scope.

Section TorLabelled.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram := scalar_reset_pmp_tor_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Definition input step_no := sail_board_macro_input 0x80000000 sys0 step_no false.
Local Notation tor_inputs := (scalar_reset_pmp_tor_inputs disk sectors).

Definition scalar_reset_pmp_tor_expected_outcomes : list HartOutcome :=
  [HRetired; HRetired; HRetired; HRetired; HRetired;
   HTrap false (exception_code ExcIllegalInstr) (zext64 scalar_reset_pmp_denied_word)].

Theorem scalar_exact_board_reset_pmp_tor_typed_schedule :
  exists boundaries trapped,
    sail_macro_schedule handle
      (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
        scalar_exact_board_tor_replay_input ram disk sectors i s m /\ scalar_pmp_slot16_round_safe 0x80000000 i s m)
      s0 mem0 tor_inputs boundaries trapped mem0 /\
    sail_schedule_outcomes handle s0 mem0 tor_inputs boundaries
      scalar_reset_pmp_tor_expected_outcomes.
Proof.
  destruct scalar_reset_pmp_tor_image_fetches as (Hu & Ha & Hc & He & Hr & Hd).
  destruct (scalar_exact_board_reset_pmp_tor_user_denial_with_pc ram disk sectors
    (input 1) (input 2) (input 3) (input 4) (input 5)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hu Ha Hc He Hr Hd)
    as (after_u & after_a & after_c & machine & user & trapped & tu & tr & td & Hru & Hol & Hus
      & (Hpa & ta & Hra) & (Hpc & tc & Hrc) & (Hpe & te & Hre) & Hpr & Hrr & Huser & Huserpc & Hpd & Hrd).
  exists [(false, after_u, mem0, tu); (false, after_a, mem0, ta);
    (false, after_c, mem0, tc); (false, machine, mem0, te);
    (false, user, mem0, tr); (false, trapped, mem0, td)], trapped.
  cbn [scalar_reset_pmp_tor_inputs map].
  split.
  {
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
  }
  unfold scalar_reset_pmp_tor_expected_outcomes.
  econstructor; [exact Hru| |].
  { exact (scalar_tor_upper_retires _ _ _ _ _ _ _ Hol Hru). }
  econstructor; [exact Hra| |].
  { eapply (scalar_tor_csr_retires (input 1)); [reflexivity|exact Hpa|exact Hra]. }
  econstructor; [exact Hrc| |].
  { eapply (scalar_tor_csr_retires (input 2)); [reflexivity|exact Hpc|exact Hrc]. }
  econstructor; [exact Hre| |].
  { eapply (scalar_tor_csr_retires (input 3)); [reflexivity|exact Hpe|exact Hre]. }
  econstructor; [exact Hrr| |].
  { exact (scalar_tor_xret_retires _ _ _ _ _ _ _
      (proj1 (scalar_exact_board_mret_phases_supply_certificate _ _ _ Hpr)) Hrr). }
  econstructor; [exact Hrd| |constructor].
  refine (scalar_tor_denial_observes_fetched_word (input 5) user (sys_rom sys0)
    (sys_ram sys0) scalar_reset_pmp_denied_word false trapped mem0 td eq_refl
    _ _ Hpd Hrd).
  - rewrite Huserpc. reflexivity.
  - rewrite Huserpc. exact Hd.

Qed.

End TorLabelled.
