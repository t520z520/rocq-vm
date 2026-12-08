(** * The actual six reset TOR rounds admitted for fetch-only replay *)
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
  ScalarAccessExactBoardResetPmpTorSchedule ScalarAccessExactBoardPmpTorFetchOnlyPhases.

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

Theorem scalar_exact_board_reset_pmp_tor_fetch_only_schedule :
  exists boundaries trapped,
    sail_macro_schedule handle scalar_exact_board_tor_fetch_only_input
      s0 mem0 tor_inputs boundaries trapped mem0.
Proof.
  destruct scalar_reset_pmp_tor_image_fetches as (Hu & Ha & Hc & He & Hr & Hd).
  destruct (scalar_exact_board_reset_pmp_tor_user_denial ram disk sectors
    (input 1) (input 2) (input 3) (input 4) (input 5)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hu Ha Hc He Hr Hd)
    as (after_u & after_a & after_c & machine & user & trapped & tu & tr & td & Hru & Hol & _
      & (Hpa & ta & Hra) & (Hpc & tc & Hrc) & (Hpe & te & Hre) & Hpr & Hrr & _ & Hpd & Hrd).
  exists [(false, after_u, mem0, tu); (false, after_a, mem0, ta);
    (false, after_c, mem0, tc); (false, machine, mem0, te);
    (false, user, mem0, tr); (false, trapped, mem0, td)], trapped.
  cbn [scalar_reset_pmp_tor_inputs map].
  econstructor; [|exact Hru|].
  { left. exact Hol. }
  econstructor; [|exact Hra|].
  { exact (scalar_exact_board_tor_prelude_fetch_only_input TorPreludeAddress
      (input 1) after_u mem0 eq_refl eq_refl Hpa). }
  econstructor; [|exact Hrc|].
  { exact (scalar_exact_board_tor_prelude_fetch_only_input TorPreludeConfig
      (input 2) after_a mem0 eq_refl eq_refl Hpc). }
  econstructor; [|exact Hre|].
  { exact (scalar_exact_board_tor_prelude_fetch_only_input TorPreludeTarget
      (input 3) after_c mem0 eq_refl eq_refl Hpe). }
  econstructor; [|exact Hrr|].
  { right. right. right. right. left.
    exact (proj1 (scalar_exact_board_mret_phases_supply_certificate _ _ _ Hpr)). }
  econstructor; [|exact Hrd|constructor].
  right. right. right. right. right.
  exact (scalar_exact_board_denied_pmp_fetch_only_input (input 5) user mem0 eq_refl eq_refl Hpd).
Qed.
End TorLabelled.
