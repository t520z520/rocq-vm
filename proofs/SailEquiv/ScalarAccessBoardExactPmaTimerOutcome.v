(** * Label exact observed timer rounds with their routed device transaction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule BoardMmioTrace
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaTimerStore
  ScalarAccessBoardExactPmaObservedTimerLoad ScalarAccessBoardExactPmaObservedTimerStore
  ScalarAccessBoardExactPmaMtimeStore ScalarAccessBoardExactPmaObservedMtimeStore
  ScalarAccessBoardExactPmaMsipStore ScalarAccessBoardExactPmaObservedMsipStore.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardExactPmaObservedClintWordStore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMsipWordStoreRound
  ScalarAccessBoardExactPmaObservedMsipWordStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_timer_load_txn sys timer : BusTxn :=
  (BusLoad (scalar_board_clint_timer_address timer) W8 RData,
   BusOk (scalar_board_clint_timer_value timer (sys_clint sys))).

Inductive scalar_exact_board_timer_effect (sys : SysState) : BusTxn -> SysState -> Prop :=
| ScalarExactBoardTimerRead timer :
    scalar_exact_board_timer_effect sys (scalar_exact_board_timer_load_txn sys timer) sys
| ScalarExactBoardTimerCompareWrite value :
    scalar_exact_board_timer_effect sys (scalar_source_mtimecmp0_store_txn value)
      (scalar_source_write_mtimecmp0 sys value)
| ScalarExactBoardTimerTimeWrite value :
    scalar_exact_board_timer_effect sys (scalar_source_mtime_store_txn value)
      (scalar_source_write_mtime sys value)
| ScalarExactBoardClintSoftwareWrite value :
    scalar_exact_board_timer_effect sys (scalar_source_msip0_store_txn value)
      (scalar_source_write_msip0 sys value)
| ScalarExactBoardClintTimerWordWrite compare high data :
    scalar_exact_board_timer_effect sys (scalar_source_clint_timer_word_store_txn compare high data)
      (scalar_source_write_clint_timer_word compare high sys data)
| ScalarExactBoardClintSoftwareWordWrite data :
    scalar_exact_board_timer_effect sys (scalar_source_msip0_word_store_txn data)
      (scalar_source_write_msip0 sys (zext64 data)).


Local Lemma scalar_exact_board_active_timer_retirement_observes i s mem waiting trace info :
  sail_macro_observation handle (input_step_no i) false (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s mem waiting trace HRetired.
Proof.
  intro Htyped. pose proof (proj1 Htyped) as Hactive.
  unfold sail_macro_observes_hart_outcome. rewrite Hactive.
  exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
    (ST.Step_Execute (ST.Retire_Success tt, info))).
  exact (conj Htyped eq_refl).
Qed.

Section ExactTimerOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Record scalar_exact_board_timer_outcome_round i sys h s waiting sys_data sys' h' final trace
    (observation : HartMacroObservation) (transaction : BusTxn) : Prop := {
  timer_outcome_source : hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
    h sys observation h' sys_data;
  timer_outcome_effect : scalar_exact_board_timer_effect sys transaction sys_data;
  timer_outcome_mmio : board_mmio_trace board (macro_bus_trace observation) = [transaction];
  timer_outcome_retired : macro_boundary_outcome observation = HRetired;
  timer_outcome_observed : sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s (board_memory sys) waiting trace (macro_boundary_outcome observation);
  timer_outcome_clocked : scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final;
  timer_outcome_boundary : boundary sys' h' final
}.

Definition scalar_exact_board_timer_outcome_matcher
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting final final_mem trace,
    boundary sys h s ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
    exists sys_data sys' h' observation transaction,
      final_mem = board_memory sys' /\
      scalar_exact_board_timer_outcome_round i sys h s waiting sys_data sys' h' final trace
        observation transaction.

Theorem scalar_exact_board_observed_timer_load_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_timer_load_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & timer & rd & rs & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_timer_load_round timer initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rd rs delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hclock & Hnext & Hmem).
  set (txn := scalar_exact_board_timer_load_txn sys timer).
  exists sys, sys', h', (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardTimerRead.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_mtimecmp0_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_mtimecmp0_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_mtimecmp0_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
  set (value := read_xreg h rs2).
  set (txn := scalar_source_mtimecmp0_store_txn value).
  eexists (scalar_source_write_mtimecmp0 sys value), _, _,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardTimerCompareWrite.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_mtime_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_mtime_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_mtime_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
  set (value := read_xreg h rs2).
  set (txn := scalar_source_mtime_store_txn value).
  eexists (scalar_source_write_mtime sys value), _, _,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardTimerTimeWrite.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_msip0_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_msip0_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_msip0_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
  set (value := read_xreg h rs2).
  set (txn := scalar_source_msip0_store_txn value).
  eexists (scalar_source_write_msip0 sys value), _, _,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintSoftwareWrite.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.
Theorem scalar_exact_board_observed_msip0_word_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_msip0_word_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_msip0_word_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
  set (data := scalar_store_payload W4 (read_xreg h rs2)).
  set (txn := scalar_source_msip0_word_store_txn data).
  eexists (scalar_source_write_msip0 sys (zext64 data)), _, _,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintSoftwareWordWrite.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.
Theorem scalar_exact_board_observed_clint_timer_word_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_timer_word_store_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & rs1 & rs2 & delta & compare & high & Htyped & Hcompressed & Hop & Hdecode &
      Hva & Hmachine & Hallowed).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_timer_retirement_observes i s (board_memory sys)
    waiting trace info Htyped) as Hretired.
  destruct (scalar_exact_board_reachable_observed_clint_timer_word_store_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2 delta compare high Hboundary Hrun Hretired
    ltac:(now rewrite Hactive) Hcompressed Hop Hdecode Hva Hmachine Hallowed)
    as (_ & fetch_txns & tlb & ic & Hmmio & Hsource & Hclock & _ & _ & Hnext & Hmem & _ & _).
  set (data := scalar_store_payload W4 (read_xreg h rs2)).
  set (txn := scalar_source_clint_timer_word_store_txn compare high data).
  eexists (scalar_source_write_clint_timer_word compare high sys data), _, _,
    (mkHartMacroObservation HRetired (fetch_txns ++ [txn])), txn.
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintTimerWordWrite.
  - exact Hmmio.
  - reflexivity.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
Qed.

Definition scalar_exact_board_observed_timer_outcome_input i s mem : Prop :=
  scalar_exact_board_observed_timer_load_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_mtimecmp0_store_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_timer_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher scalar_exact_board_observed_timer_outcome_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hload | Hstore] Hrun.
  - exact (scalar_exact_board_observed_timer_load_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hload Hrun).
  - exact (scalar_exact_board_observed_mtimecmp0_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hstore Hrun).
Qed.

Definition scalar_exact_board_observed_extended_timer_outcome_input i s mem : Prop :=
  scalar_exact_board_observed_timer_outcome_input i s mem \/
  scalar_exact_board_observed_mtime_store_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_extended_timer_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher scalar_exact_board_observed_extended_timer_outcome_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hprevious | Htime] Hrun.
  - exact (scalar_exact_board_observed_timer_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - exact (scalar_exact_board_observed_mtime_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Htime Hrun).
Qed.

Definition scalar_exact_board_observed_clint_outcome_input i s mem : Prop :=
  scalar_exact_board_observed_extended_timer_outcome_input i s mem \/
  scalar_exact_board_observed_msip0_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_timer_word_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_msip0_word_store_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_clint_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher scalar_exact_board_observed_clint_outcome_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hprevious | [Hsoftware | [Hword | Hsoftwareword]]] Hrun.
  - exact (scalar_exact_board_observed_extended_timer_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - exact (scalar_exact_board_observed_msip0_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hsoftware Hrun).
  - exact (scalar_exact_board_observed_clint_timer_word_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hword Hrun).
  - exact (scalar_exact_board_observed_msip0_word_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hsoftwareword Hrun).
Qed.

End ExactTimerOutcomes.
