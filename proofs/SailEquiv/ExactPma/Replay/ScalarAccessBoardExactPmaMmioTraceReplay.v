(** * Exact labelled replay retaining ordered device transactions *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement RamReadAdapter RamWriteAdapter MacroSchedule ScheduledOutcomeUniqueness
  ICacheBoundary DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaDataOutcomeSchedule BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Section ExactDataOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.


Definition scalar_mmio_served_data_read (txn : BusTxn) : Prop :=
  match txn with
  | (BusLoad _ _ RData, BusOk _) => True
  | _ => False
  end.

Definition scalar_mmio_served_data_store (txn : BusTxn) : Prop :=
  match txn with
  | (BusStore _ _ _, BusOk _) => True
  | _ => False
  end.

Inductive scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace :
    HartMacroObservation -> Prop :=
| ScalarMmioTraceFromDataRound observation device :
    scalar_exact_board_data_outcome_round initial_ram disk sectors
      i sys h s waiting sys1 h1 s1 trace observation device ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation
| ScalarMmioTraceLoadFaultWithTval observation prefix fault width tval :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys observation h1 sys ->
    Forall scalar_mmio_served_data_read prefix ->
    board_mmio_trace board (macro_bus_trace observation) =
      prefix ++ [(BusLoad fault width RData, BusFault)] ->
    macro_boundary_outcome observation = HTrap false (exception_code ExcLoadAccessFault) tval ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation
| ScalarMmioTraceStoreFault observation prefix fault width value tval after_store :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys observation h1 after_store ->
    Forall scalar_mmio_served_data_store prefix ->
    board_mmio_trace board (macro_bus_trace observation) =
      prefix ++ [(BusStore fault width value, BusFault)] ->
    macro_boundary_outcome observation = HTrap false (exception_code ExcStoreAccessFault) tval ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation
| ScalarMmioTraceReadPrefixFault observation prefix fault :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys observation h1 sys ->
    Forall scalar_mmio_served_data_read prefix ->
    board_mmio_trace board (macro_bus_trace observation) = prefix ->
    macro_boundary_outcome observation = HTrap false (exception_code ExcLoadAccessFault) fault ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation
| ScalarMmioTraceNoDeviceStoreFault observation fault :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys observation h1 sys ->
    board_mmio_trace board (macro_bus_trace observation) = [] ->
    macro_boundary_outcome observation = HTrap false (exception_code ExcStoreAccessFault) fault ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation.

Lemma ScalarMmioTraceLoadFault i sys h s waiting sys1 h1 s1 trace observation prefix fault width :
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
      h sys observation h1 sys ->
    Forall scalar_mmio_served_data_read prefix ->
    board_mmio_trace board (macro_bus_trace observation) =
      prefix ++ [(BusLoad fault width RData, BusFault)] ->
    macro_boundary_outcome observation = HTrap false (exception_code ExcLoadAccessFault) fault ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) ->
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys1 h1 s1 ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation.
Proof.
  intros.
  eapply ScalarMmioTraceLoadFaultWithTval with (tval := fault); eassumption.
Qed.

Inductive scalar_exact_board_mmio_trace_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    list (HartMacroObservation * list BusTxn) -> SysState -> HartState -> Prop :=
| ScalarMmioTraceDone sys h s :
    scalar_exact_board_mmio_trace_schedule sys h s [] [] [] sys h
| ScalarMmioTraceNext sys h s i waiting sys1 h1 s1 trace observation
      inputs boundaries observations sysf hf :
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 (board_memory sys1) trace ->
    scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation ->
    scalar_exact_board_mmio_trace_schedule sys1 h1 s1 inputs boundaries observations sysf hf ->
    scalar_exact_board_mmio_trace_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries)
      ((observation, board_mmio_trace board (macro_bus_trace observation)) :: observations) sysf hf.

Theorem scalar_exact_board_mmio_trace_schedule_projects_outcomes sys h s
    inputs boundaries observations sysf hf :
  scalar_exact_board_mmio_trace_schedule sys h s inputs boundaries observations sysf hf ->
  sail_schedule_outcomes handle s (board_memory sys) inputs boundaries
    (map (fun round => macro_boundary_outcome (fst round)) observations).
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf Hrun Hround _ IH].
  - constructor.
  - econstructor; [exact Hrun| |exact IH].
    destruct Hround as [obs device Hlegacy |
      obs prefix fault width tval _ _ _ _ Hobserved _ |
      obs prefix fault width value tval after_store _ _ _ _ Hobserved _ |
      obs prefix fault _ _ _ _ Hobserved _ |
      obs fault _ _ _ Hobserved _].
    + destruct Hlegacy as [legacy_obs [_ Hobserved _ _ _] |
        data legacy_obs txn [_ _ _ _ Hobserved _ _] | legacy_obs _ Hobserved _]; exact Hobserved.
    + exact Hobserved.
    + exact Hobserved.
    + exact Hobserved.
    + exact Hobserved.
Qed.

Theorem scalar_exact_board_mmio_trace_schedule_is_relaxed sys h s
    inputs boundaries observations sysf hf :
  scalar_exact_board_mmio_trace_schedule sys h s inputs boundaries observations sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf _ Hround _ IH].
  - apply rt_refl.
  - eapply rt_trans; [|exact IH].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|].
    destruct Hround as [obs device Hlegacy |
      obs prefix fault width tval _ _ _ _ _ [[Hsilent _ _] _] |
      obs prefix fault width value tval after_store _ _ _ _ _ [[Hsilent _ _] _] |
      obs prefix fault _ _ _ _ _ [[Hsilent _ _] _] |
      obs fault _ _ _ _ [[Hsilent _ _] _]].
    + destruct Hlegacy as [legacy_obs [_ _ [[Hsilent _ _] _] _ _] |
        data legacy_obs txn [_ _ _ _ _ [[Hsilent _ _] _] _] |
        legacy_obs _ _ [[Hsilent _ _] _]]; exact Hsilent.
    + exact Hsilent.
    + exact Hsilent.
    + exact Hsilent.
    + exact Hsilent.
Qed.

Definition scalar_exact_board_mmio_trace_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s1 mem1 trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation,
      mem1 = board_memory sys1 /\ boundary sys1 h1 s1 /\
      scalar_exact_board_mmio_trace_round i sys h s waiting sys1 h1 s1 trace observation.

Theorem scalar_exact_board_replay_mmio_trace_schedule_with_matcher admissible
    s mem inputs boundaries sf memf :
  scalar_exact_board_mmio_trace_matcher admissible ->
  sail_macro_schedule handle admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys -> boundary sys h s ->
    exists sysf hf observations,
      scalar_exact_board_mmio_trace_schedule sys h s inputs boundaries observations sysf hf /\
      boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intro Hmatch.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmit Hrun Htail IH]; intros sys h Hmem Hboundary; subst mem.
  - exists sys, h, []. split; [constructor|now split].
  - destruct (Hmatch i sys h s waiting s1 mem1 trace Hboundary Hadmit Hrun)
      as (sys1 & h1 & observation & Hmemory & Hnext & Hround).
    destruct (IH sys1 h1 Hmemory Hnext) as (sysf & hf & observations & Htail' & Hfinal).
    exists sysf, hf, ((observation, board_mmio_trace board (macro_bus_trace observation)) :: observations).
    split; [|exact Hfinal]. rewrite Hmemory in Hrun |- *.
    econstructor; eassumption.
Qed.


Lemma scalar_exact_board_mmio_trace_matcher_from_data admissible :
  scalar_exact_board_data_outcome_matcher initial_ram disk sectors admissible ->
  scalar_exact_board_mmio_trace_matcher admissible.
Proof.
  intros Hmatch i sys h s waiting s1 mem1 trace Hboundary Hadmit Hrun.
  destruct (Hmatch i sys h s waiting s1 mem1 trace Hboundary Hadmit Hrun)
    as (sys1 & h1 & observation & device & Hmem & Hnext & Hround).
  exists sys1, h1, observation. split; [exact Hmem|]. split; [exact Hnext|].
  eapply ScalarMmioTraceFromDataRound. exact Hround.
Qed.

Theorem scalar_exact_board_replay_mmio_trace_schedule_from_reset_with_matcher admissible
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher admissible ->
  sail_macro_schedule handle admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule sys0 h0 s0 inputs boundaries observations sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hmatch Hschedule.
  assert (Hinitial : boundary sys0 h0 s0).
  { split.
    - split; [apply rt_refl|]. split; [apply icache_byte_matches_ram_empty|].
      apply scalar_exact_board_boundary_from_reset. lia.
    - exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_mmio_trace_schedule_with_matcher admissible s0
    (board_memory sys0) inputs boundaries sf memf Hmatch Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & observations & Hsteps & Hfinal).
  exists sysf, hf, observations. split; [exact Hsteps|]. split; [|exact Hfinal].
  exact (scalar_exact_board_mmio_trace_schedule_is_relaxed sys0 h0 s0
    inputs boundaries observations sysf hf Hsteps).
Qed.

End ExactDataOutcomes.
