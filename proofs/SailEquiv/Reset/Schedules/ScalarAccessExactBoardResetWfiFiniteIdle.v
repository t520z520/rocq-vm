(** * A concrete reset WFI entry followed by any finite number of idle rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiStart ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardWfiIdleSuffix.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_wfi_finite_idle `{FloatOps} count :
  let ram := scalar_exact_board_reset_wfi_image in
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram ∅ 0 in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (HWfiEntered :: repeat HWfiIdle count) /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) 0 /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    hart_wait hf = true /\ csr_mie (hart_csr hf) = Z_to_bv 64 0.
Proof.
  intros ram board sys s mem.
  destruct (scalar_exact_board_reset_wfi_entry_then_idle ram ∅ 0
    scalar_exact_board_reset_wfi_image_word)
    as (tlb & ic & s1 & t1 & _ & _ & _ & _ & _ & _ & Hentry & _
      & Hentry_label & _ & Hsource & _ & Hboundary & _).
  set (h1 := enter_wfi (board_to_platform_cfg board 0)
    (set_icache (set_tlb scalar_board_reset_hart tlb) ic) 4) in *.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram)) in *.
  destruct (scalar_exact_board_wfi_idle_suffix 0x80000000 count 1 sys1 h1 s1
    Hboundary eq_refl eq_refl)
    as (inputs & rounds & sysf & hf & sf & Hidle & Hnumbers & Hsteps & Hfinal & Hwait & Hmie).
  exists (sail_board_macro_input 0x80000000 sys 0 false :: inputs),
    ((true, s1, mem, t1) :: rounds), sysf, hf, sf.
  split.
  - econstructor; [exact Hentry|exact Hentry_label|exact Hidle].
  - split.
    + change (0 :: map input_step_no inputs = 0 :: scalar_wfi_idle_step_numbers count 1).
      now rewrite Hnumbers.
    + split.
      * eapply rt_trans; eassumption.
      * exact (conj Hfinal (conj Hwait Hmie)).
Qed.
