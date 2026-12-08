(** * Cold-reset register replay for either certified illegal instruction word *)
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
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardResetCertifiedReplay
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessBoardExactPmaReservedBaseOpcode
  ScalarAccessBoardExactPmaReservedBaseReplay ScalarAccessBoardExactPmaResetReservedBase
  ScalarAccessBoardExactPmaResetReservedBaseCertified
  ScalarAccessBoardExactPmaObservedUndefinedCustomCsr
  ScalarAccessBoardExactPmaResetUndefinedCustomCsrCertified.

Import ListNotations.
Open Scope Z_scope.

Section ResetKnownIllegalReplay.
Context `{FloatOps}.
Context (ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation sys0 := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation s0 := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation mem0 := (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0)).
Local Notation i := (sail_board_macro_input 0x80000000 sys0 0 false).
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary ram disk sectors).
Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_reset_known_illegal_word_replay (raw : bv 32%N) :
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
    scalar_pmp_slot16_round_safe 0x80000000 i s0 mem0.
Proof.
  cbv zeta.
  intros Hword [-> | ->].
  - destruct (scalar_exact_board_reset_reserved_base_trap ram disk sectors Hword)
      as (trapped_sys & trapped_hart & final & trace & txns & Hrun & _ & Hlabel & _).
    destruct (scalar_exact_board_reset_reserved_base_certified ram disk sectors Hword)
      as (Hphase & Hsafe).
    assert (Hcanonical : scalar_exact_board_reserved_base_fetch_input
        (scalar_exact_board_register_input s0 0) s0 mem0).
    { unfold scalar_exact_board_reserved_base_fetch_input in Hphase |- *.
      destruct Hphase as (_ & _ & Hfetch).
      split; [reflexivity|]. split; [reflexivity|exact Hfetch]. }
    set (final_mem := mkSailPhysicalMemory (sys_rom trapped_sys) (sys_ram trapped_sys)).
    destruct (scalar_exact_board_replay_reset_certified_ram_round ram disk sectors
      scalar_exact_board_reserved_base_fetch_input false final final_mem trace _
      (scalar_exact_board_reserved_base_fetch_ram_outcome_matcher ram disk sectors)
      Hcanonical Hrun Hlabel Hsafe)
      as (canonical & sysf & hf & observations & Hreplay).
    exists final, final_mem, trace, canonical, sysf, hf, observations.
    exact (conj Hrun (conj Hlabel Hreplay)).
  - destruct (scalar_exact_board_reset_undefined_custom_csr_certified_actual ram disk sectors Hword)
      as (Hphase & Hsafe & final & trace & Hrun & Hlabel).
    assert (Hcanonical : scalar_exact_board_observed_illegal_custom_m_csr_input
        (scalar_exact_board_register_input s0 0) s0 mem0).
    { unfold scalar_exact_board_observed_illegal_custom_m_csr_input in Hphase |- *.
      destruct Hphase as (_ & _ & Hobserve).
      split; [reflexivity|]. split; [reflexivity|exact Hobserve]. }
    destruct (scalar_exact_board_replay_reset_certified_ram_round ram disk sectors
      scalar_exact_board_observed_illegal_custom_m_csr_input false final mem0 trace _
      (scalar_exact_board_observed_illegal_custom_m_csr_ram_outcome_matcher ram disk sectors)
      Hcanonical Hrun Hlabel Hsafe)
      as (canonical & sysf & hf & observations & Hreplay).
    exists final, mem0, trace, canonical, sysf, hf, observations.
    exact (conj Hrun (conj Hlabel Hreplay)).
Qed.
End ResetKnownIllegalReplay.
