(** * Register-sampled reset replay of the concrete reserved base instruction *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness BoundaryOutcomeAgreement
  MacroScheduleTwoWayReplay DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRegisterReplayBeforeInstruction ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessExactBoardRegisterReplaySingleton
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaReservedBaseOpcode ScalarAccessBoardExactPmaReservedBaseReplay
  ScalarAccessBoardExactPmaResetReservedBase ScalarAccessBoardExactPmaResetReservedBaseCertified
  ScalarAccessPmpSlot16CertifiedSchedule ICacheBoundary SailBoardInputs.

Import ListNotations.
Open Scope Z_scope.

Section ReservedBaseRegisterReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_reserved_base_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).
Local Notation label := (HTrap false (exception_code ExcIllegalInstr)
  (zext64 scalar_reserved_base_word)).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_reset_reserved_base_replays_register_inputs :
  exists rounds final mf canonical sysf hf observations,
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall2 scalar_board_run_inputs_agree canonical [i] /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sys0, scalar_board_reset_hart) canonical [label] (sysf, hf) /\
    sail_macro_schedule handle (fun _ _ _ => True) s0 mem0 [i] rounds final mf /\
    sail_schedule_outcomes handle s0 mem0 [i] rounds [label] /\
    boundary (sysf, hf) final mf /\
    scalar_pmp_slot16_round_safe 0x80000000 i s0 mem0.
Proof.
  destruct (scalar_exact_board_reset_reserved_base_trap ram disk sectors
    scalar_reset_reserved_base_image_fetch)
    as (sys' & h' & final & trace & txns & Hrun & _ & Hlabel & _).
  destruct (scalar_exact_board_reset_reserved_base_certified ram disk sectors
    scalar_reset_reserved_base_image_fetch) as (Hfetch & Hsafe).
  set (mf := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
  set (rounds := [(false, final, mf, trace)]).
  assert (Hinitial : boundary (sys0, scalar_board_reset_hart) s0 mem0).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  assert (Hcanonical : scalar_exact_board_reserved_base_fetch_input
      (scalar_exact_board_register_input s0 0) s0 mem0).
  { unfold scalar_exact_board_reserved_base_fetch_input in Hfetch |- *.
    destruct Hfetch as (_ & _ & Hphase).
    split; [reflexivity|]. split; [reflexivity|exact Hphase]. }
  destruct (scalar_exact_board_register_replay_singleton_before_instruction ram disk sectors
    scalar_exact_board_reserved_base_fetch_input sys0 scalar_board_reset_hart i
    s0 mem0 false final mf trace label
    (scalar_exact_board_register_board_reserved_base_matcher ram disk sectors)
    Hinitial eq_refl eq_refl Hcanonical Hrun Hlabel)
    as (canonical & sysf & hf & observations & Hlabels & Hinputs & Hrelaxed & Hsource & Hfinal).
  exists rounds, final, mf, canonical, sysf, hf, observations.
  split; [exact Hlabels|]. split; [exact Hinputs|]. split; [exact Hrelaxed|].
  split; [exact Hsource|].
  split.
  - econstructor; [exact I|exact Hrun|constructor].
  - split.
    + econstructor; [exact Hrun|exact Hlabel|constructor].
    + exact (conj Hfinal Hsafe).
Qed.
End ReservedBaseRegisterReplay.
