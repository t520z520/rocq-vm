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
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardExactPmaObservedClintWordStore
  ScalarAccessBoardClintWordLoadRoute.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMsipWordStoreRound
  ScalarAccessBoardExactPmaObservedMsipWordStore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMsipWideLoadRoute.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowLoadFault ScalarAccessBoardExactPmaObservedClintNarrowFault
  ScalarAccessBoardExactPmaClintNarrowStoreFault ScalarAccessBoardExactPmaClintNarrowStoreFaultRound
  ScalarAccessBoardExactPmaObservedClintNarrowStoreFault.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintMisalignedWordLoadFault
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessBoardExactPmaObservedClintMisalignedWordLoadRound
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource
  ScalarAccessBoardExactPmaClintWordMisalignedStoreData
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreRound ScalarAccessBoardExactPmaObservedClintWordPlusTwoStoreFault
  ScalarAccessBoardExactPmaObservedCompressedClintMisalignedWordLoad
  ScalarAccessBoardExactPmaObservedCompressedClintMisalignedWordStore
  ScalarAccessBoardExactPmaClintW8SubwordLoadSource ScalarAccessBoardExactPmaObservedClintW8SubwordLoad ScalarAccessBoardExactPmaObservedCompressedClintW8SubwordLoad
  ScalarAccessBoardExactPmaClintW8SubwordStoreSource ScalarAccessBoardExactPmaClintW8SubwordStoreRound
  ScalarAccessBoardExactPmaObservedClintW8SubwordStore ScalarAccessBoardExactPmaObservedCompressedClintW8SubwordStore.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowVirtual ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaObservedClintNarrowWindow ScalarAccessBoardExactPmaClintOddHalfwordWindowPhysical
  ScalarAccessBoardExactPmaObservedClintOddHalfwordWindow.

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
| ScalarExactBoardClintMsipWideRead :
    scalar_exact_board_timer_effect sys (scalar_clint_msip0_w8_load_txn (sys_clint sys)) sys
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
      (scalar_source_write_msip0 sys (zext64 data))
| ScalarExactBoardClintWordRead target :
    scalar_exact_board_timer_effect sys (scalar_clint_word_load_txn target (sys_clint sys)) sys
| ScalarExactBoardClintNarrowLoadFault target w :
    w = W1 \/ w = W2 ->
    scalar_exact_board_timer_effect sys (scalar_clint_narrow_load_fault_txn target w) sys
| ScalarExactBoardClintNarrowStoreFault target w source :
    w = W1 \/ w = W2 ->
    scalar_exact_board_timer_effect sys (scalar_clint_narrow_store_mmio_fault_txn target w source) sys
| ScalarExactBoardClintW8SubwordStoreFault target upper offset source :
    scalar_exact_board_timer_effect sys (scalar_clint_w8_subword_store_mmio_fault_txn target upper offset source) sys
| ScalarExactBoardClintW8SubwordLoadFault target upper offset :
    scalar_exact_board_timer_effect sys (scalar_clint_w8_subword_load_fault_txn target upper offset) sys
| ScalarExactBoardClintWordMisalignedLoadFault target offset :
    scalar_exact_board_timer_effect sys (scalar_clint_word_misaligned_load_txn target offset) sys
| ScalarExactBoardClintWordMisalignedStoreFault target offset source :
    scalar_exact_board_timer_effect sys (scalar_clint_word_misaligned_store_mmio_fault_txn target offset source) sys
| ScalarExactBoardClintWindowLoadFault addr w :
    scalar_clint_narrow_window_access addr w ->
    scalar_exact_board_timer_effect sys (scalar_clint_window_load_fault_txn addr w) sys
| ScalarExactBoardClintWindowStoreFault addr w source :
    scalar_clint_narrow_window_access addr w ->
    scalar_exact_board_timer_effect sys (scalar_clint_window_store_mmio_fault_txn addr w source) sys.

Lemma ScalarExactBoardClintWordPlusTwoStoreFault sys target source :
  scalar_exact_board_timer_effect sys (scalar_clint_word_plus_two_store_mmio_fault_txn target source) sys.
Proof.
  exact (ScalarExactBoardClintWordMisalignedStoreFault sys target ScalarClintWordPlusTwo source).
Qed.

Lemma ScalarExactBoardClintWordPlusTwoLoadFault sys target :
  scalar_exact_board_timer_effect sys (scalar_clint_word_plus_two_fault_txn target) sys.
Proof.
  exact (ScalarExactBoardClintWordMisalignedLoadFault sys target ScalarClintWordPlusTwo).
Qed.

Lemma ScalarExactBoardClintMisalignedWordLoadFault sys :
  scalar_exact_board_timer_effect sys scalar_clint_misaligned_word_load_fault_txn sys.
Proof.
  exact (ScalarExactBoardClintWordPlusTwoLoadFault sys ScalarClintWordMsip0).
Qed.

Definition scalar_exact_board_timer_transaction_outcome (transaction : BusTxn) : HartOutcome :=
  match transaction with
  | (BusLoad address _ RData, BusFault) =>
      HTrap false (exception_code ExcLoadAccessFault) address
  | (BusStore address _ _, BusFault) =>
      HTrap false (exception_code ExcStoreAccessFault) address
  | _ => HRetired
  end.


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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintWordOddOffsetLoadFault
  ScalarAccessBoardExactPmaClintHalfwordOddOffsetStoreSource ScalarAccessBoardExactPmaClintHalfwordOddOffsetStoreRound
  ScalarAccessBoardExactPmaObservedClintHalfwordOddOffsetLoad ScalarAccessBoardExactPmaObservedClintHalfwordOddOffsetStore.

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
  timer_outcome_label :
    macro_boundary_outcome observation = scalar_exact_board_timer_transaction_outcome transaction;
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

Theorem scalar_exact_board_observed_clint_narrow_load_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_narrow_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_narrow_load_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (target & w & fetch_txns & sys' & h' & Hnarrow & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_address target).
  set (txn := scalar_clint_narrow_load_fault_txn target w).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - now apply ScalarExactBoardClintNarrowLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_narrow_store_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_narrow_store_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_narrow_store_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (target & w & rs2 & fetch_txns & sys' & h' & Hnarrow & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_address target).
  set (txn := scalar_clint_narrow_store_fault_txn target w (read_xreg h rs2)).
  set (device_txn := scalar_clint_narrow_store_mmio_fault_txn target w (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - now apply ScalarExactBoardClintNarrowStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_word_misaligned_load_fault_outcome_matcher target offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_word_misaligned_load_fault_input initial_ram disk sectors target offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_word_misaligned_load_fault_round initial_ram disk sectors target offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_misaligned_addr target offset).
  set (txn := scalar_clint_word_misaligned_load_txn target offset).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWordMisalignedLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_w8_subword_load_fault_outcome_matcher target upper offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_w8_subword_load_fault_input initial_ram disk sectors target upper offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_w8_subword_load_fault_round initial_ram disk sectors target upper offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_w8_subword_load_addr target upper offset).
  set (txn := scalar_clint_w8_subword_load_fault_txn target upper offset).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintW8SubwordLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_w8_subword_load_fault_outcome_matcher target upper offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_compressed_clint_w8_subword_load_fault_input initial_ram disk sectors target upper offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_w8_subword_load_fault_round initial_ram disk sectors target upper offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_w8_subword_load_addr target upper offset).
  set (txn := scalar_clint_w8_subword_load_fault_txn target upper offset).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintW8SubwordLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_word_misaligned_load_fault_outcome_matcher target offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_compressed_clint_word_misaligned_load_fault_input initial_ram disk sectors target offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_word_misaligned_load_fault_round initial_ram disk sectors target offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_misaligned_addr target offset).
  set (txn := scalar_clint_word_misaligned_load_txn target offset).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWordMisalignedLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_word_plus_two_load_fault_outcome_matcher target :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_word_plus_two_load_fault_input initial_ram disk sectors target).
Proof.
  exact (scalar_exact_board_observed_clint_word_misaligned_load_fault_outcome_matcher target ScalarClintWordPlusTwo).
Qed.

Theorem scalar_exact_board_observed_clint_misaligned_word_load_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_misaligned_word_load_fault_input initial_ram disk sectors).
Proof.
  exact (scalar_exact_board_observed_clint_word_plus_two_load_fault_outcome_matcher ScalarClintWordMsip0).
Qed.

Theorem scalar_exact_board_observed_clint_word_misaligned_store_fault_outcome_matcher offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_word_misaligned_store_fault_input initial_ram disk sectors offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_word_misaligned_store_fault_round initial_ram disk sectors offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (target & rs2 & fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_misaligned_addr target offset).
  set (txn := scalar_clint_word_misaligned_store_fault_txn target offset (read_xreg h rs2)).
  set (device_txn := scalar_clint_word_misaligned_store_mmio_fault_txn target offset (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWordMisalignedStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_w8_subword_store_fault_outcome_matcher upper offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_w8_subword_store_fault_input initial_ram disk sectors upper offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_w8_subword_store_fault_round initial_ram disk sectors upper offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (target & rs2 & fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_w8_subword_load_addr target upper offset).
  set (txn := scalar_clint_w8_subword_store_fault_txn target upper offset (read_xreg h rs2)).
  set (device_txn := scalar_clint_w8_subword_store_mmio_fault_txn target upper offset (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintW8SubwordStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_w8_subword_store_fault_outcome_matcher target upper offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_compressed_clint_w8_subword_store_fault_input initial_ram disk sectors target upper offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_w8_subword_store_fault_round initial_ram disk sectors target upper offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (rs2 & fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_w8_subword_load_addr target upper offset).
  set (txn := scalar_clint_w8_subword_store_fault_txn target upper offset (read_xreg h rs2)).
  set (device_txn := scalar_clint_w8_subword_store_mmio_fault_txn target upper offset (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintW8SubwordStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_word_misaligned_store_fault_outcome_matcher target offset :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_compressed_clint_word_misaligned_store_fault_input initial_ram disk sectors target offset).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_word_misaligned_store_fault_round initial_ram disk sectors target offset
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (rs2 & fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_misaligned_addr target offset).
  set (txn := scalar_clint_word_misaligned_store_fault_txn target offset (read_xreg h rs2)).
  set (device_txn := scalar_clint_word_misaligned_store_mmio_fault_txn target offset (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWordMisalignedStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_word_plus_two_store_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_word_plus_two_store_fault_input initial_ram disk sectors).
Proof.
  exact (scalar_exact_board_observed_clint_word_misaligned_store_fault_outcome_matcher ScalarClintWordPlusTwo).
Qed.

Theorem scalar_exact_board_observed_clint_halfword_odd_offset_load_fault_outcome_matcher target plus_three :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_halfword_odd_offset_load_fault_input initial_ram disk sectors target plus_three).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_halfword_odd_offset_load_fault_round initial_ram disk sectors target plus_three
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_odd_offset_addr target plus_three).
  set (txn := scalar_clint_word_odd_offset_fault_txn target plus_three).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - exact (ScalarExactBoardClintWordMisalignedLoadFault sys target (ScalarClintWordOddOffset plus_three)).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_halfword_odd_offset_store_fault_outcome_matcher plus_three :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_halfword_odd_offset_store_fault_input initial_ram disk sectors plus_three).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_halfword_odd_offset_store_fault_round initial_ram disk sectors plus_three
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (target & rs2 & fetch_txns & sys' & h' & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (addr := scalar_clint_word_odd_offset_addr target plus_three).
  set (txn := scalar_clint_halfword_odd_offset_store_fault_txn target plus_three (read_xreg h rs2)).
  set (device_txn := scalar_clint_halfword_odd_offset_store_mmio_fault_txn target plus_three (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - exact (ScalarExactBoardClintWordMisalignedStoreFault sys target (ScalarClintWordOddOffset plus_three) (read_xreg h rs2)).
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_narrow_window_load_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_narrow_window_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_narrow_window_load_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & w & fetch_txns & sys' & h' & Hnarrow & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr w).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - now apply ScalarExactBoardClintWindowLoadFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_narrow_window_store_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_narrow_window_store_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_narrow_window_store_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & w & rs2 & fetch_txns & sys' & h' & Hnarrow & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_store_fault_txn addr w (read_xreg h rs2)).
  set (device_txn := scalar_clint_window_store_mmio_fault_txn addr w (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - now apply ScalarExactBoardClintWindowStoreFault.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_window_odd_halfword_load_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_window_odd_halfword_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_window_odd_halfword_load_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_load_fault_txn addr W1).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) addr)
    (fetch_txns ++ [txn])), txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowLoadFault.
    split; [now left|]. split.
    + exact (ScalarAccessBoardExactPmaClintOddHalfwordWindowPhysical.scalar_clint_odd_halfword_first_byte addr Hscope).
    + apply Z.rem_1_r.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Theorem scalar_exact_board_observed_clint_window_odd_halfword_store_fault_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher
    (scalar_exact_board_observed_clint_window_odd_halfword_store_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hinput Hrun.
  destruct (scalar_exact_board_observed_clint_window_odd_halfword_store_fault_round initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hinput Hrun)
    as (addr & rs2 & fetch_txns & sys' & h' & Hscope & Hmmio & Hsource & Hobserved & Hmemory & Hclock & Hnext).
  set (txn := scalar_clint_window_store_fault_txn addr W1 (read_xreg h rs2)).
  set (device_txn := scalar_clint_window_store_mmio_fault_txn addr W1 (read_xreg h rs2)).
  exists sys, sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) addr)
    (fetch_txns ++ [txn])), device_txn.
  split; [exact Hmemory|]. constructor.
  - exact Hsource.
  - apply ScalarExactBoardClintWindowStoreFault.
    split; [now left|]. split.
    + exact (ScalarAccessBoardExactPmaClintOddHalfwordWindowPhysical.scalar_clint_odd_halfword_first_byte addr Hscope).
    + apply Z.rem_1_r.
  - exact Hmmio.
  - reflexivity.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
Qed.

Definition scalar_exact_board_observed_clint_outcome_input i s mem : Prop :=
  scalar_exact_board_observed_extended_timer_outcome_input i s mem \/
  scalar_exact_board_observed_msip0_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_timer_word_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_msip0_word_store_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_narrow_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_narrow_store_fault_input initial_ram disk sectors i s mem \/
  (exists target offset, scalar_exact_board_observed_compressed_clint_word_misaligned_store_fault_input
    initial_ram disk sectors target offset i s mem) \/
  (exists offset, scalar_exact_board_observed_clint_word_misaligned_store_fault_input initial_ram disk sectors offset i s mem) \/
  (exists target upper offset,
    scalar_exact_board_observed_compressed_clint_w8_subword_store_fault_input
      initial_ram disk sectors target upper offset i s mem) \/
  (exists upper offset,
    scalar_exact_board_observed_clint_w8_subword_store_fault_input
      initial_ram disk sectors upper offset i s mem) \/
  (exists target upper offset,
    scalar_exact_board_observed_clint_w8_subword_load_fault_input
      initial_ram disk sectors target upper offset i s mem \/
    scalar_exact_board_observed_compressed_clint_w8_subword_load_fault_input
      initial_ram disk sectors target upper offset i s mem) \/
  (exists target offset,
    scalar_exact_board_observed_clint_word_misaligned_load_fault_input
      initial_ram disk sectors target offset i s mem \/
    scalar_exact_board_observed_compressed_clint_word_misaligned_load_fault_input
      initial_ram disk sectors target offset i s mem) \/
  (exists target plus_three,
    scalar_exact_board_observed_clint_halfword_odd_offset_load_fault_input
      initial_ram disk sectors target plus_three i s mem) \/
  (exists plus_three,
    scalar_exact_board_observed_clint_halfword_odd_offset_store_fault_input
      initial_ram disk sectors plus_three i s mem) \/
  scalar_exact_board_observed_clint_narrow_window_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_narrow_window_store_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_window_odd_halfword_load_fault_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_clint_window_odd_halfword_store_fault_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_clint_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher scalar_exact_board_observed_clint_outcome_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hprevious | [Hsoftware | [Hword | [Hsoftwareword | [Hnarrow | [Hnarrow_store | [(store_target & store_offset & Hcompressed_misaligned_store) | [(store_offset & Hmisaligned_store) | [(cw8_target & cw8_upper & cw8_offset & Hcw8_store) | [(w8_store_upper & w8_store_offset & Hw8_store) | [(w8_target & upper & w8_offset & [Hw8 | Hcw8]) | [(target & offset & [Hmisaligned_word | Hcompressed_misaligned_word]) | [(half_target & plus_three & Hlh) | [(plus_three & Hsh) | [Hwindow_load | [Hwindow_store | [Hodd_window_load | Hodd_window_store]]]]]]]]]]]]]]]]] Hrun.
  - exact (scalar_exact_board_observed_extended_timer_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hprevious Hrun).
  - exact (scalar_exact_board_observed_msip0_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hsoftware Hrun).
  - exact (scalar_exact_board_observed_clint_timer_word_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hword Hrun).
  - exact (scalar_exact_board_observed_msip0_word_store_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hsoftwareword Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_load_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hnarrow Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_store_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hnarrow_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_word_misaligned_store_fault_outcome_matcher
      store_target store_offset i sys h s waiting final final_mem trace Hboundary Hcompressed_misaligned_store Hrun).
  - exact (scalar_exact_board_observed_clint_word_misaligned_store_fault_outcome_matcher store_offset
      i sys h s waiting final final_mem trace Hboundary Hmisaligned_store Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_subword_store_fault_outcome_matcher
      cw8_target cw8_upper cw8_offset i sys h s waiting final final_mem trace Hboundary Hcw8_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_subword_store_fault_outcome_matcher w8_store_upper w8_store_offset
      i sys h s waiting final final_mem trace Hboundary Hw8_store Hrun).
  - exact (scalar_exact_board_observed_clint_w8_subword_load_fault_outcome_matcher w8_target upper w8_offset
      i sys h s waiting final final_mem trace Hboundary Hw8 Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_w8_subword_load_fault_outcome_matcher w8_target upper w8_offset
      i sys h s waiting final final_mem trace Hboundary Hcw8 Hrun).
  - exact (scalar_exact_board_observed_clint_word_misaligned_load_fault_outcome_matcher target offset
      i sys h s waiting final final_mem trace Hboundary Hmisaligned_word Hrun).
  - exact (scalar_exact_board_observed_compressed_clint_word_misaligned_load_fault_outcome_matcher target offset
      i sys h s waiting final final_mem trace Hboundary Hcompressed_misaligned_word Hrun).
  - exact (scalar_exact_board_observed_clint_halfword_odd_offset_load_fault_outcome_matcher half_target plus_three
      i sys h s waiting final final_mem trace Hboundary Hlh Hrun).
  - exact (scalar_exact_board_observed_clint_halfword_odd_offset_store_fault_outcome_matcher plus_three
      i sys h s waiting final final_mem trace Hboundary Hsh Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_window_load_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hwindow_load Hrun).
  - exact (scalar_exact_board_observed_clint_narrow_window_store_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hwindow_store Hrun).
  - exact (scalar_exact_board_observed_clint_window_odd_halfword_load_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hodd_window_load Hrun).
  - exact (scalar_exact_board_observed_clint_window_odd_halfword_store_fault_outcome_matcher
      i sys h s waiting final final_mem trace Hboundary Hodd_window_store Hrun).
Qed.

End ExactTimerOutcomes.
