(** * Ordered replay of translated split reads across architectural widths *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness MacroSchedule
  BoardMmioTrace DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaCertifiedMatcherReplay ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaTranslatedSplitMemoryLoadReplay
  ScalarAccessBoardExactPmaTranslatedLoadWalkTrapSourceReplay
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighTranslationFaultReplayWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighSigFaultReplayWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighClintFaultReplayWidth
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadSourceReplay
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighProtectionFaultReplay
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadRamHighReplay
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighBootRomReplay
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighSigReplay.

Section TranslatedAnyWidthSplitReadReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_any_width_split_read_input i s mem : Prop :=
  scalar_exact_board_translated_load_walk_trap_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_split_memory_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_memory_low_high_translation_fault_width_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_memory_low_high_sig_fault_width_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_memory_low_high_clint_fault_width_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_split_load_replay_input initial_ram disk sectors i s mem \/
  scalar_exact_board_clint_translated_accepted_first_load_high_protection_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_translated_split_load_ram_high_input initial_ram disk sectors i s mem \/
  scalar_exact_board_clint_translated_split_load_high_boot_rom_input initial_ram disk sectors i s mem \/
  scalar_exact_board_clint_translated_split_load_high_sig_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_translated_any_width_split_read_source_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_any_width_split_read_input.
Proof.
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_load_walk_trap_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_split_memory_load_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_memory_low_high_translation_fault_width_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_memory_low_high_sig_fault_width_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_memory_low_high_clint_fault_width_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_split_load_source_labelled_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_clint_translated_accepted_first_load_high_protection_fault_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_translated_split_load_ram_high_source_matcher initial_ram disk sectors). }
  apply scalar_exact_board_source_labelled_matcher_union.
  { exact (scalar_exact_board_clint_translated_split_load_high_boot_rom_source_matcher initial_ram disk sectors). }
  exact (scalar_exact_board_clint_translated_split_load_high_sig_source_matcher initial_ram disk sectors).
Qed.

Theorem scalar_exact_board_replay_translated_any_width_split_read_from_reset prior
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors prior ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (prior i s m \/ scalar_exact_board_translated_any_width_split_read_input i s m) /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_source_labelled_schedule sys0 h0 observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hprior Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_source_labelled_matcher_union.
  - exact Hprior.
  - exact scalar_exact_board_translated_any_width_split_read_source_matcher.
Qed.

End TranslatedAnyWidthSplitReadReplay.
