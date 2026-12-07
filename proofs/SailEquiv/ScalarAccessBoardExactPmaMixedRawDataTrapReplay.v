(** * Replay mixed exact-board instructions and raw data trap rounds from reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule DirectRelaxedBoard ScalarAccessPointerMask ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardRelatedReplay ScalarAccessBoardExactPmaMixedReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawDecodedDataTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRawSplitStoreTrapWithLowBytes
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardExactPmaTrapControlFromBoundary
  ScalarAccessBoardMachinePmmLegalize ScalarAccessBoardMachinePmmFramedChain ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section MixedRawDataTrapReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_machine_pmm_boundary sys h s : Prop :=
  boundary sys h s /\ scalar_pmm_disabled s PrivM.

Definition scalar_exact_board_mixed_pmm_admissible i s mem : Prop :=
  scalar_exact_board_mixed_admissible initial_ram disk sectors i s mem /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_sail_trace_keeps_mseccfg trace = true \/ scalar_pmm_disabled final PrivM.

Definition scalar_exact_board_mixed_raw_data_trap_admissible i s mem : Prop :=
  scalar_exact_board_mixed_pmm_admissible i s mem \/
  scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_raw_split_store_low_byte_cache_trap_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_mixed_raw_data_trap_round i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary sys h s ->
  scalar_exact_board_mixed_raw_data_trap_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros (Hinvariant & Hpmm) [(Hmixed & Hkeep) | Hraw] Hactual.
  - assert (Hone : sail_macro_schedule handle
        (scalar_exact_board_mixed_admissible initial_ram disk sectors)
        s (board_memory sys) [i] [(waiting, final, final_mem, trace)] final final_mem).
    { econstructor; [exact Hmixed|exact Hactual|constructor]. }
    destruct (realize_exact_board_mixed_schedule initial_ram disk sectors s (board_memory sys)
      [i] [(waiting, final, final_mem, trace)] final final_mem Hone sys h eq_refl Hinvariant)
      as (sys' & h' & Hreplay & Hnext & Hmemory).
    assert (Hpmm' : scalar_pmm_disabled final PrivM).
    { destruct (Hkeep waiting final final_mem trace Hactual) as [Htrace|Hdisabled]; [|exact Hdisabled].
      apply scalar_sail_trace_keeps_mseccfg_correct in Htrace.
      pose proof (sail_scalar_trace_preserves_register board _ _ _ _ _ _ _ Hactual Htrace) as Hlookup.
      unfold scalar_pmm_disabled in *.
      change (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) final =
        ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) in Hlookup.
      now rewrite Hlookup. }
    exists sys', h'. split.
    + exact (scalar_board_related_replay_has_source_schedule board boundary
        sys h s [i] [(waiting, final, final_mem, trace)] sys' h' Hreplay).
    + exact (conj (conj Hnext Hpmm') Hmemory).
  - assert (Hmatched : exists sys' h' observation,
      final_mem = board_memory sys' /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
        waiting sys' h' final trace observation).
    { destruct Hraw as [Hdecoded | Hlow].
      - exact (scalar_exact_board_ram_outcome_schedule_with_raw_data_traps_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm Hdecoded Hactual).
      - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
          i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hactual].
        right. now apply scalar_exact_board_observed_raw_split_store_low_byte_cache_trap_is_framed. }
    destruct Hmatched
      as (sys' & h' & observation & Hmemory & Hround).
    destruct Hround as [_ _ [[Hsilent _ _] _] Hnext Hcontrols].
    exists sys', h'. split; [exact Hsilent|]. split; [|exact Hmemory].
    exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Theorem scalar_exact_board_replay_mixed_raw_data_trap_schedule s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_mixed_raw_data_trap_admissible
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> scalar_exact_board_machine_pmm_boundary sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board scalar_exact_board_machine_pmm_boundary
        sys h s inputs boundaries sysf hf /\
      scalar_exact_board_machine_pmm_boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  induction 1 as [s mem |s mem i waiting final final_mem trace inputs boundaries sf memf
    Hadmissible Hrun Htail IH]; intros sys h Hmem Hboundary.
  - exists sys, h. split; [constructor|now split].
  - subst mem.
    destruct (scalar_exact_board_mixed_raw_data_trap_round i sys h s waiting final final_mem trace
      Hboundary Hadmissible Hrun) as (sys' & h' & Hsilent & Hnext & Hmemory).
    destruct (IH sys' h' Hmemory Hnext) as (sysf & hf & Hreplay & Hfinal & Hfinal_mem).
    exists sysf, hf. split; [|exact (conj Hfinal Hfinal_mem)].
    rewrite Hmemory in Hrun |- *.
    exact (ScalarBoardRelatedReplayNext board scalar_exact_board_machine_pmm_boundary
      sys h s i waiting sys' h' final trace inputs boundaries sysf hf Hsilent Hrun Hnext Hreplay).
Qed.

Theorem scalar_exact_board_replay_mixed_raw_data_trap_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_raw_data_trap_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board scalar_exact_board_machine_pmm_boundary
      sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    scalar_exact_board_machine_pmm_boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  assert (Hinitial : scalar_exact_board_machine_pmm_boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_mixed_raw_data_trap_schedule s0 (board_memory sys0)
    inputs boundaries sf memf Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & Hreplay & Hboundary & Hmemory).
  exists sysf, hf. split; [exact Hreplay|]. split; [|exact (conj Hboundary Hmemory)].
  exact (scalar_board_related_replay_has_relaxed_source_schedule board
    scalar_exact_board_machine_pmm_boundary sys0 h0 s0 inputs boundaries sysf hf eq_refl Hreplay).
Qed.
End MixedRawDataTrapReplay.
