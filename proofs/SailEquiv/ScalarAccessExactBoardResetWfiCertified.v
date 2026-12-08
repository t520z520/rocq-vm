(** * A concrete WFI entry and idle schedule with typed certificates at reset *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScheduledOutcomeUniqueness SailBoardInputs BareFetch PCBridge ClockBridge HartStateEquiv
  MachineRegisterEquiv WfiEquiv_ActiveBody SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiStart ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardAlignedWfiWitness
  ScalarAccessExactBoardWfiIdleWitness ScalarAccessExactBoardWfiIdleLabelledPhase
  ScalarAccessExactBoardPmpCsrWithWfiEntryReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_wfi_has_certified_schedule `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  ram_word32 ram (hart_pc h) = wfi_base_word ->
  exists tlb ic s1 s2 t1 t2,
    let h1 := enter_wfi (board_to_platform_cfg board 0) (set_icache (set_tlb h tlb) ic) 4 in
    let sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram) in
    sail_macro_schedule handle (scalar_exact_board_pmp_csr_or_wfi_entry_phases ram disk sectors) s mem
      [sail_board_macro_input 0x80000000 sys 0 false; sail_board_macro_input 0x80000000 sys1 1 false]
      [(true, s1, mem, t1); (true, s2, mem, t2)] s2 mem /\
    sail_schedule_outcomes handle s mem
      [sail_board_macro_input 0x80000000 sys 0 false; sail_board_macro_input 0x80000000 sys1 1 false]
      [(true, s1, mem, t1); (true, s2, mem, t2)] [HWfiEntered; HWfiIdle].
Proof.
  intros board sys h s mem handle Hword.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hpc : hart_pc h = sail_pc s) by exact (R_hart_pc _ _ Hhart).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  assert (Hmie : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Hdomain : scalar_exact_board_bare_ram_fetch_domain 0x80000000 (hart_csr h) PrivM s ram).
  { unfold scalar_exact_board_bare_ram_fetch_domain. cbv beta zeta.
    split; [lia|]. split; [exact (R_hart_pmp _ _ Hhart)|].
    split; [apply reset_hart_pmp_addresses_legal|].
    split.
    { apply (scalar_paging_registers_from_hart h s PrivM Hhart).
      - apply reset_hart_scalar_paging_profile.
      - apply reset_hart_satp_mode_legal. }
    split; [reflexivity|].
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    split; [exact (scalar_exact_board_sv39_pma _ _ Hcontrols)|].
    split; [exact (scalar_exact_board_sv39_htif _ _ Hcontrols)|].
    left. rewrite <- Hpc. split; [exact scalar_board_reset_pc_aligned|].
    split; [rewrite Hword; reflexivity|].
    split; [exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize)|reflexivity]. }
  destruct (scalar_exact_board_reset_wfi_entry_then_idle ram disk sectors Hword)
    as (tlb & ic & s1 & t1 & t2 & Hactive & Hpriv & _ & _ & _ & Hentry & Hidle
      & Hentered & Hwaiting_label & _ & _ & Hboundary1 & _).
  exists tlb, ic, s1, (tick_clock_state (sample_retirement_state (sail_mip_before_callback s1))), t1, t2.
  intros h1 sys1.
  assert (Hentry_phase : scalar_exact_board_wfi_entry_round_phases
    (sail_board_macro_input 0x80000000 sys 0 false) s mem).
  { apply (scalar_exact_board_aligned_wfi_phases_from_configured_state
      (sail_board_macro_input 0x80000000 sys 0 false) s (sys_rom sys) ram (hart_csr h) PrivM eq_refl eq_refl (or_introl eq_refl)
      HS Hactive Hpriv (R_hart_no_landing_pad _ _ Hhart) Hmie).
    - rewrite <- Hpc. exact scalar_board_reset_pc_aligned.
    - rewrite <- Hpc. exact Hword.
    - exact Hdomain. }
  assert (Hidle_phase : scalar_exact_board_wfi_idle_round_phases
    (sail_board_macro_input 0x80000000 sys1 1 false) s1 mem).
  { change (R_scalar_exact_board_boundary 0x80000000 sys1 h1 s1) in Hboundary1.
    destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary1 eq_refl) as (info & Hwaiting & _).
    assert (HS1 : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s1)) ('b"1") = true).
    { rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary1). reflexivity. }
    apply (scalar_exact_board_wfi_idle_phases_from_zero_mie
      (sail_board_macro_input 0x80000000 sys1 1 false) s1 mem info eq_refl eq_refl HS1 Hwaiting).
    change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s1 = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _
      (scalar_exact_boundary_hart _ _ _ _ Hboundary1))). reflexivity. }
  split.
  - econstructor.
    + right. exact Hentry_phase.
    + exact Hentry.
    + econstructor.
      * left. left. right. exact Hidle_phase.
      * exact Hidle.
      * constructor.
  - econstructor.
    + exact Hentry.
    + exact Hentered.
    + econstructor.
      * exact Hidle.
      * exact Hwaiting_label.
      * constructor.
Qed.
