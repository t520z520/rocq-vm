(** * Observable slot 16 safety of the certified cold-reset illegal rounds *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SeqMacroOutcome BoundaryOutcomeAgreement BareFetch
  MacroScheduleTwoWayReplay ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessExactBoardRegisterInput
  ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessBoardExactPmaReservedBaseOpcode ScalarAccessBoardExactPmaResetUndefinedCustomCsrCertified
  ScalarAccessExactBoardResetKnownIllegalReplay.

Import ListNotations.
Open Scope Z_scope.

Section ResetKnownIllegalTrace.
Context `{FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).
Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_reset_known_illegal_word_safe_replay (raw : bv 32%N) :
  let label := HTrap false (exception_code ExcIllegalInstr) (zext64 raw) in
  ram_word32 ram (hart_pc scalar_board_reset_hart) = raw ->
  raw = scalar_reserved_base_word \/ raw = scalar_reset_undefined_custom_csr_word ->
  exists final final_mem trace canonical sysf hf observations,
    sail_macro_step handle 0 false (fun _ => true) s0 mem0 false final final_mem trace /\
    sail_macro_observes_hart_outcome handle 0 false s0 mem0 false trace label /\
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall2 scalar_board_run_inputs_agree canonical [i] /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sys0, scalar_board_reset_hart) canonical [label] (sysf, hf) /\
    boundary (sysf, hf) final final_mem /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros label Hword Hdecode.
  destruct (scalar_exact_board_reset_known_illegal_word_replay ram disk sectors raw Hword Hdecode)
    as (final & final_mem & trace & canonical & sysf & hf & observations
      & Hrun & Hobserve & Hlabels & Hinputs & Hrelaxed & Hsource & Hfinal & Hsafe).
  pose proof (scalar_pmp_slot16_certified_reset_round_preserves_guard
    0x80000000 i mem0 false final final_mem trace Hrun Hsafe) as Hguard.
  exists final, final_mem, trace, canonical, sysf, hf, observations.
  exact (conj Hrun (conj Hobserve (conj Hlabels (conj Hinputs (conj Hrelaxed
    (conj Hsource (conj Hfinal Hguard))))))).
Qed.
End ResetKnownIllegalTrace.
