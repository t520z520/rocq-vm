(** Match actual routed ECALL and EBREAK traps from a typed Sail observation. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSoftwareTrapGeneratedApertureRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSoftwareTrapDecodeInversion.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRun.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSoftwareTrapGeneratedApertureRaw.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt
  BoundaryOutcomeAgreement SailMacroOutcome SeqMacroOutcome SailMacroTickResult.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Section ObservedSoftwareTrapApertureRaw.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ebreak_observed_aperture_round_from_raw
    (i : MacroSchedule.macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (raw : word32)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list RamWriteAdapter.SailEvent) fault_priv context fault_pc info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false 3 (hart_pc h), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  decode32 raw = Some I_EBreak ->
  sail_macro_observes_hart_outcome handle (MacroSchedule.input_step_no i) false s
    (memory sys) waiting trace (HTrap false 3 (hart_pc h)) ->
  sail_macro_observation handle (MacroSchedule.input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  MacroSchedule.input_exit_wait i = false ->
  MacroSchedule.macro_ticks_once i ->
  sail_macro_step handle (MacroSchedule.input_step_no i) (MacroSchedule.input_exit_wait i) (MacroSchedule.input_tick i)
    s (memory sys) waiting final final_mem trace ->
  exists sys' obs,
    waiting = false /\
    final_mem = memory sys' /\
    obs = SeqMacroOutcome.mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns /\
    ScalarAccessBoardExactPmaRamOutcomeSchedule.scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys' source_end final trace obs.
Proof.
  intros initial Hinv Hstep Haperture Hroute Hdecode Hobserved Htyped
    Hcompressed Hbits Hexit Hticks Hrun.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (MacroSchedule.input_step_no i) (MacroSchedule.input_exit_wait i)
    (MacroSchedule.input_tick i) (fun _ => true) s (memory sys) waiting final final_mem trace
    (Hticks waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
    initial_ram disk sectors sys h s (MacroSchedule.input_step_no i)
    waiting final final_mem trace 3 (hart_pc h)
    fault_priv context fault_pc info raw Hinv Hnormalized Hobserved Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatching & _).
  destruct Hmatching as (_ & _ & _ & Hfetch & _).
  pose proof Hinv as (_ & _ & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (MacroSchedule.input_step_no i) waiting final final_mem trace 3 (hart_pc h)
    Hboundary Hwait Hnormalized Hobserved) as Hnone.
  exact (scalar_exact_board_ebreak_generated_aperture_round_from_raw
    initial_ram disk sectors i sys sysbody h source_end s event_txns raw fetched tf
    waiting final final_mem trace
    Hinv Hwait Hnone Hstep Haperture Hroute Hdecode Hfetch Hexit Hticks Hrun).
Qed.

Theorem scalar_exact_board_ecall_observed_aperture_round_from_raw
    (i : MacroSchedule.macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (raw : word32)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list RamWriteAdapter.SailEvent) fault_priv context fault_pc info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  let cause := exception_code (ScalarAccessSourceRoutedEbreakClassifier.scalar_source_ecall_exception h) in
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false cause (Z_to_bv 64 0), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  decode32 raw = Some I_ECall ->
  sail_macro_observes_hart_outcome handle (MacroSchedule.input_step_no i) false s
    (memory sys) waiting trace (HTrap false cause (Z_to_bv 64 0)) ->
  sail_macro_observation handle (MacroSchedule.input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  MacroSchedule.input_exit_wait i = false ->
  MacroSchedule.macro_ticks_once i ->
  sail_macro_step handle (MacroSchedule.input_step_no i) (MacroSchedule.input_exit_wait i) (MacroSchedule.input_tick i)
    s (memory sys) waiting final final_mem trace ->
  exists sys' obs,
    waiting = false /\
    final_mem = memory sys' /\
    obs = SeqMacroOutcome.mkHartMacroObservation
      (HTrap false (exception_code (ScalarAccessSourceRoutedEbreakClassifier.scalar_source_ecall_exception h))
        (Z_to_bv 64 0)) event_txns /\
    ScalarAccessBoardExactPmaRamOutcomeSchedule.scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys' source_end final trace obs.
Proof.
  intros initial Hinv cause Hstep Haperture Hroute Hdecode Hobserved Htyped
    Hcompressed Hbits Hexit Hticks Hrun.
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (MacroSchedule.input_step_no i) (MacroSchedule.input_exit_wait i)
    (MacroSchedule.input_tick i) (fun _ => true) s (memory sys) waiting final final_mem trace
    (Hticks waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches
    initial_ram disk sectors sys h s (MacroSchedule.input_step_no i)
    waiting final final_mem trace cause (Z_to_bv 64 0)
    fault_priv context fault_pc info raw Hinv Hnormalized Hobserved Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & tf & Hmatching & _).
  destruct Hmatching as (_ & _ & _ & Hfetch & _).
  pose proof Hinv as (_ & _ & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s
    (MacroSchedule.input_step_no i) waiting final final_mem trace cause (Z_to_bv 64 0)
    Hboundary Hwait Hnormalized Hobserved) as Hnone.
  exact (scalar_exact_board_ecall_generated_aperture_round_from_raw
    initial_ram disk sectors i sys sysbody h source_end s event_txns raw fetched tf
    waiting final final_mem trace
    Hinv Hwait Hnone Hstep Haperture Hroute Hdecode Hfetch Hexit Hticks Hrun).
Qed.

End ObservedSoftwareTrapApertureRaw.
