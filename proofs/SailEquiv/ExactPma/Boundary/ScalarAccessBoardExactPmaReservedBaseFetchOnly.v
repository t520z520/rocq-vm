(** * Add the reserved base instruction to synchronized fetch-only replay *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism SailPhysicalBus
  SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv MacroSchedule SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessBoardExactPmaReservedBaseOpcode
  ScalarAccessBoardExactPmaReservedBaseFromFetch ScalarAccessBoardExactPmaReservedBaseReplay
  ScalarAccessBoardExactPmaResetReservedBase ScalarAccessBoardExactPmaResetReservedBaseCertified
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma SailBoardInputs
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessExactBoardRegisterReplaySynchronized ScalarAccessExactBoardRegisterReplayFetchOnlyTrace
  ScheduledOutcomeUniqueness.

Import ListNotations.
Open Scope Z_scope.

Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reserved_base_fetch_only_matcher `{FloatOps}
    ram disk sectors :
  scalar_exact_board_fetch_only_outcome_matcher ram disk sectors scalar_exact_board_reserved_base_fetch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hactive & Hdispatch & Hfetch) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  destruct (scalar_exact_board_reserved_base_from_fetch ram disk sectors i sys h s
    Hinvariant Hwait Hdispatch Hfetch)
    as (sys' & h' & final' & trace' & txns & Hexpected & Hsource & Hlabel & Hclock & Hnext & Hcontrols & Hempty & _).
  rewrite Hexit, Htick in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hexpected)
    as (-> & -> & -> & ->).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 scalar_reserved_base_word)) txns).
  split; [reflexivity|]. split; [|exact Hempty]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) false trace' (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reserved_base_word))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Section ReservedBaseSynchronized.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_reserved_base_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (board_memory sys0).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation label := (HTrap false (exception_code ExcIllegalInstr) (zext64 scalar_reserved_base_word)).

Theorem scalar_exact_board_reset_reserved_base_synchronized_replay :
  exists final final_mem trace dst observations,
    scalar_exact_board_synchronized_register_schedule ram disk sectors
      (sys0, scalar_board_reset_hart) s0 mem0 [i] [(false, final, final_mem, trace)]
      observations dst final final_mem /\
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall (fun round => snd round = []) observations /\
    Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final.
Proof.
  destruct (scalar_exact_board_reset_reserved_base_trap ram disk sectors scalar_reset_reserved_base_image_fetch)
    as (trapped_sys & trapped_hart & final & trace & txns & Hrun & _ & Hlabel & _).
  destruct (scalar_exact_board_reset_reserved_base_certified ram disk sectors scalar_reset_reserved_base_image_fetch)
    as (Hadmit & Hsafe).
  set (final_mem := board_memory trapped_sys).
  set (rounds := [(false, final, final_mem, trace)]).
  assert (Hschedule : sail_macro_schedule handle scalar_exact_board_reserved_base_fetch_input
    s0 mem0 [i] rounds final final_mem).
  { unfold rounds. econstructor; [exact Hadmit|exact Hrun|constructor]. }
  destruct (scalar_exact_board_synchronized_fetch_only_schedule_from_reset ram disk sectors
    scalar_exact_board_reserved_base_fetch_input [i] rounds final final_mem
    (scalar_exact_board_reserved_base_fetch_only_matcher ram disk sectors) Hschedule)
    as (dst & observations & Hsync & Hempty).
  destruct (scalar_exact_board_synchronized_register_schedule_projects ram disk sectors
    (sys0, scalar_board_reset_hart) s0 mem0 [i] rounds observations dst final final_mem Hsync)
    as (_ & Hactual_labels & _ & _).
  assert (Hliteral_label : sail_schedule_outcomes handle s0 mem0 [i] rounds [label]).
  { unfold rounds. econstructor; [exact Hrun|exact Hlabel|constructor]. }
  pose proof (sail_schedule_outcomes_unique handle s0 mem0 [i] rounds _ _
    Hactual_labels Hliteral_label) as Hlabels.
  pose proof (scalar_pmp_slot16_certified_reset_round_preserves_guard
    0x80000000 i mem0 false final final_mem trace Hrun Hsafe) as Hguard.
  exists final, final_mem, trace, dst, observations.
  exact (conj Hsync (conj Hlabels (conj Hempty Hguard))).
Qed.
End ReservedBaseSynchronized.
