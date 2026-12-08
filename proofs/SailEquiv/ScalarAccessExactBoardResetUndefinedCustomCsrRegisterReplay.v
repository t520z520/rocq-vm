(** * Cold-reset register replay of a concrete unimplemented custom CSR *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement BareFetch SailBoardInputs
  MacroScheduleTwoWayReplay ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardMachinePmmLegalize
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessExactBoardRegisterReplaySingleton ScalarAccessExactBoardRelaxedTraceReplay
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaObservedUndefinedCustomCsr
  ScalarAccessBoardExactPmaResetUndefinedCustomCsrCertified
  ScalarAccessPmpSlot16CertifiedSchedule ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_reset_undefined_custom_csr_image : RamState :=
  mem_write_bytes empty_ram (Z_to_bv 64 0x80000000)
    (word_to_le_bytes W4 (Z_to_bv 64 (bv_unsigned scalar_reset_undefined_custom_csr_word))).

Lemma scalar_reset_undefined_custom_csr_image_fetch :
  ram_word32 scalar_reset_undefined_custom_csr_image (hart_pc scalar_board_reset_hart) =
    scalar_reset_undefined_custom_csr_word.
Proof. rewrite scalar_reset_undefined_custom_csr_word_bits. apply bv_eq. vm_compute. reflexivity. Qed.

Section CustomCsrRegisterReplay.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_undefined_custom_csr_image.
Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).
Local Notation label := (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x7ff02073)).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_reset_undefined_custom_csr_replays_register_inputs :
  exists final trace canonical sysf hf observations,
    sail_macro_step handle 0 false (fun _ => true) s0 mem0 false final mem0 trace /\
    sail_macro_observes_hart_outcome handle 0 false s0 mem0 false trace label /\
    map (fun round => macro_boundary_outcome (fst round)) observations = [label] /\
    Forall2 scalar_board_run_inputs_agree canonical [i] /\
    scalar_exact_board_relaxed_trace_schedule sys0 scalar_board_reset_hart observations sysf hf /\
    source_outcome_schedule scalar_exact_board_clocked_source_step
      (sys0, scalar_board_reset_hart) canonical [label] (sysf, hf) /\
    boundary (sysf, hf) final mem0 /\
    scalar_pmp_slot16_round_safe 0x80000000 i s0 mem0.
Proof.
  destruct (scalar_exact_board_reset_undefined_custom_csr_certified_actual ram disk sectors
    scalar_reset_undefined_custom_csr_image_fetch)
    as (Hadmit & Hsafe & final & trace & Hrun & Hlabel).
  assert (Htval : zext64 scalar_reset_undefined_custom_csr_word = Z_to_bv 64 0x7ff02073).
  { rewrite scalar_reset_undefined_custom_csr_word_bits. apply bv_eq. reflexivity. }
  rewrite Htval in Hlabel.
  assert (Hinitial : boundary (sys0, scalar_board_reset_hart) s0 mem0).
  { split; [|reflexivity]. split.
    - split; [apply rt_refl|].
      split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  assert (Hcanonical : scalar_exact_board_observed_illegal_custom_m_csr_input
      (scalar_exact_board_register_input s0 0) s0 mem0).
  { unfold scalar_exact_board_observed_illegal_custom_m_csr_input in Hadmit |- *.
    destruct Hadmit as (_ & _ & Hphase).
    split; [reflexivity|]. split; [reflexivity|exact Hphase]. }
  pose proof (scalar_exact_board_register_board_before_instruction_matcher
    ram disk sectors scalar_exact_board_observed_illegal_custom_m_csr_input
    (scalar_exact_board_observed_illegal_custom_m_csr_ram_outcome_matcher ram disk sectors)) as Hmatcher.
  destruct (scalar_exact_board_register_replay_singleton_before_instruction ram disk sectors
    scalar_exact_board_observed_illegal_custom_m_csr_input sys0 scalar_board_reset_hart i
    s0 mem0 false final mem0 trace label Hmatcher Hinitial eq_refl eq_refl Hcanonical Hrun Hlabel)
    as (canonical & sysf & hf & observations & Hlabels & Hinputs & Hrelaxed & Hsource & Hfinal).
  exists final, trace, canonical, sysf, hf, observations.
  exact (conj Hrun (conj Hlabel (conj Hlabels (conj Hinputs (conj Hrelaxed
    (conj Hsource (conj Hfinal Hsafe))))))).
Qed.
End CustomCsrRegisterReplay.
