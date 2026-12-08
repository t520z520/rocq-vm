(** * Actual guarded six-round schedule for the concrete TOR fixture *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludePath
  ScalarAccessExactBoardResetPmpTorImage ScalarAccessExactBoardResetPmpTorUserDenial
  ScalarAccessExactBoardPmpTorReplayPhases.

Import ListNotations.
Open Scope Z_scope.

Section TorLabelled.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Definition ram := scalar_reset_pmp_tor_image.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sys0 := scalar_board_reset_sys 0x80000000 ram disk sectors.
Local Definition s0 := scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000).
Local Definition mem0 := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0).
Local Definition input step_no := sail_board_macro_input 0x80000000 sys0 step_no false.

Definition scalar_reset_pmp_tor_inputs := map input [0; 1; 2; 3; 4; 5].

Theorem scalar_exact_board_reset_pmp_tor_schedule_certificate :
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

End TorLabelled.
