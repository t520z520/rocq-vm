(** * Replay the concrete WFI entry and idle prefix from exact reset *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard SailBoardInputs
  BareFetch WfiEquiv_ActiveBody
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiStart ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardPmpCsrWithWfiEntryReplay
  ScalarAccessExactBoardResetWfiCertified.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_replay_concrete_reset_wfi `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys0 := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0) in
  ram_word32 ram (hart_pc h0) = wfi_base_word ->
  exists inputs rounds sf sysf hf observations,
    scalar_exact_board_mmio_trace_schedule ram disk sectors sys0 h0 s0
      inputs rounds observations sysf hf /\
    sail_schedule_outcomes (sail_scalar_physical_effects board) s0 mem inputs rounds
      [HWfiEntered; HWfiIdle] /\
    map (fun round => macro_boundary_outcome (fst round)) observations = [HWfiEntered; HWfiIdle] /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary ram disk sectors sysf hf sf /\
    mem = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board sys0 h0 s0 mem Hword.
  destruct (scalar_exact_board_reset_wfi_has_certified_schedule ram disk sectors Hword)
    as (tlb & ic & s1 & s2 & t1 & t2 & Hschedule & Hlabels).
  set (h1 := enter_wfi (board_to_platform_cfg board 0) (set_icache (set_tlb h0 tlb) ic) 4).
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys0 ram)).
  set (inputs := [sail_board_macro_input 0x80000000 sys0 0 false;
                  sail_board_macro_input 0x80000000 sys1 1 false]).
  set (rounds := [(true, s1, mem, t1); (true, s2, mem, t2)]).
  destruct (scalar_exact_board_replay_pmp_csr_with_wfi_entry_from_phases ram disk sectors
    inputs rounds s2 mem Hschedule) as (sysf & hf & observations & Htrace & Hobs & Hsteps & Hboundary & Hmemory & Hsafe & Hslot).
  pose proof (sail_schedule_outcomes_unique (sail_scalar_physical_effects board) s0 mem
    inputs rounds _ _ Hobs Hlabels) as Hsame.
  exists inputs, rounds, s2, sysf, hf, observations.
  exact (conj Htrace (conj Hlabels (conj Hsame (conj Hsteps (conj Hboundary (conj Hmemory (conj Hsafe Hslot))))))).
Qed.
