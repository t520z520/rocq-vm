(** * Give typed WFI entry and User-mode WFI trap their exact labels *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaLabelledWaiting
  ScalarAccessBoardExactPmaObservedWfiEntry ScalarAccessBoardExactPmaObservedUserWfiTrap
  WfiEquiv_ActiveBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactLabelledWfiInstruction.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_labelled_wfi_entry_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_wfi_entry_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hbits).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_wfi_entry_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info (conj Hinvariant Hpmm)
    Hrun Htyped Hbits)
    as (_ & Hobs & txns & tlb & ic & Hsource & Hsteps & [Hnext _] & Hmem & Hcontrols).
  set (h' := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HWfiEntered txns).
  split; [exact Hmem|].
  constructor; [exact Hsource| | |exact Hnext|exact Hcontrols].
  - now rewrite Hexit.
  - rewrite Hmem in Hrun.
    pose proof Hnext as (_ & _ & Hexact).
    exact (scalar_exact_board_clocked_postlude_from_exact (input_step_no i) sys h s
      h' final waiting trace (sys_ram sys) Hsteps Hrun Hexact Hcontrols).
Qed.

Theorem scalar_exact_board_labelled_user_wfi_trap_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_user_wfi_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hbits).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_user_wfi_trap_with_controls initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info Hinvariant Hrun Htyped Hbits)
    as (_ & _ & _ & Hobs & txns & tlb & ic & Hsource & Hclock & Hnext & Hmem & Hcontrols).
  set (tval := zext64 wfi_base_word).
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) tval).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists sys', htrap, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr) tval) txns).
  split; [exact Hmem|].
  constructor; [exact Hsource| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ExactLabelledWfiInstruction.
