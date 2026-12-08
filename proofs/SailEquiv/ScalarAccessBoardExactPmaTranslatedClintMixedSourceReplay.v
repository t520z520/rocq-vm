(** * Ordered source replay of translated CLINT scalar rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome ScheduledOutcomeUniqueness MacroSchedule
  DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedClintExtendedSourceReplay
  ScalarAccessBoardExactPmaTranslatedPartialStoreFaultSourceReplay
  ScalarAccessBoardExactPmaTranslatedClintLowRamHighStoreSourceReplay
  ScalarAccessBoardExactPmaTranslatedRamLowSigStoreSourceReplay
  ScalarAccessBoardExactPmaTranslatedRamLowClintHighStoreFaultReplay.

Import ListNotations.
Open Scope Z_scope.

Section TranslatedClintReplayExtension.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_translated_clint_mixed_input i s mem : Prop :=
  scalar_exact_board_translated_clint_extended_input initial_ram disk sectors i s mem \/
  (scalar_exact_board_translated_partial_store_fault_replay_input initial_ram disk sectors i s mem \/
   (scalar_exact_board_translated_clint_low_ram_high_store_replay_input initial_ram disk sectors i s mem \/
    (scalar_exact_board_translated_ram_low_sig_store_replay_input initial_ram disk sectors i s mem \/
     scalar_exact_board_translated_ram_low_clint_high_store_fault_input initial_ram disk sectors i s mem))).

Theorem scalar_exact_board_translated_clint_mixed_matcher :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    scalar_exact_board_translated_clint_mixed_input.
Proof.
  unfold scalar_exact_board_translated_clint_mixed_input.
  apply scalar_exact_board_source_labelled_matcher_union.
  - apply scalar_exact_board_translated_clint_extended_matcher.
  - apply scalar_exact_board_source_labelled_matcher_union.
    + apply scalar_exact_board_translated_partial_store_fault_source_labelled_matcher.
    + apply scalar_exact_board_source_labelled_matcher_union.
      * apply scalar_exact_board_translated_clint_low_ram_high_store_source_labelled_matcher.
      * apply scalar_exact_board_source_labelled_matcher_union.
        { apply scalar_exact_board_translated_ram_low_sig_store_source_labelled_matcher. }
        apply scalar_exact_board_translated_ram_low_clint_high_store_fault_source_matcher.
Qed.

Theorem scalar_exact_board_replay_translated_clint_source_mixed_from_reset extra
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors extra ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      (extra i s m \/ scalar_exact_board_translated_clint_mixed_input i s m) /\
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
  intros sys0 h0 s0 Hextra Hschedule.
  eapply scalar_exact_board_source_labelled_replay_from_reset; [|exact Hschedule].
  apply scalar_exact_board_source_labelled_matcher_union.
  - exact Hextra.
  - exact scalar_exact_board_translated_clint_mixed_matcher.
Qed.

End TranslatedClintReplayExtension.
