(** * Cold-reset register replay of a certified before-instruction phase *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SeqMacroOutcome BoundaryOutcomeAgreement
  MacroScheduleTwoWayReplay ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaClockedSourceSchedule
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessExactBoardRegisterReplaySingleton ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessPmpSlot16CertifiedSchedule ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Section ResetCertifiedReplay.
Context `{FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_replay_reset_certified_ram_round
    phase waiting final final_mem trace label :
  scalar_exact_board_ram_outcome_matcher ram disk sectors phase ->
  phase (scalar_exact_board_register_input s0 0) s0 mem0 ->
  sail_macro_step handle 0 false (fun _ => true) s0 mem0 waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle 0 false s0 mem0 waiting trace label ->
  scalar_pmp_slot16_round_safe 0x80000000 i s0 mem0 ->
  exists canonical sysf hf observations,
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall2 scalar_board_run_inputs_agree canonical [i] /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sys0, scalar_board_reset_hart) canonical [label] (sysf, hf) /\
    boundary (sysf, hf) final final_mem /\
    scalar_pmp_slot16_round_safe 0x80000000 i s0 mem0.
Proof.
  intros Hram Hphase Hrun Hlabel Hsafe.
  assert (Hinitial : boundary (sys0, scalar_board_reset_hart) s0 mem0).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  pose proof (scalar_exact_board_register_board_before_instruction_matcher
    ram disk sectors phase Hram) as Hmatcher.
  destruct (scalar_exact_board_register_replay_singleton_before_instruction ram disk sectors
    phase sys0 scalar_board_reset_hart i s0 mem0 waiting final final_mem trace label
    Hmatcher Hinitial eq_refl eq_refl Hphase Hrun Hlabel)
    as (canonical & sysf & hf & observations & Hlabels & Hinputs & Hrelaxed & Hsource & Hfinal).
  exists canonical, sysf, hf, observations.
  exact (conj Hlabels (conj Hinputs (conj Hrelaxed (conj Hsource (conj Hfinal Hsafe))))).
Qed.
End ResetCertifiedReplay.
