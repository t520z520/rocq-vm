(** Accept an arbitrary fetched word for generated ECALL/EBREAK aperture rounds.
    Decode inversion pins it to the existing canonical generated word. *)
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
Import ListNotations.
Open Scope Z_scope.

Section GeneratedSoftwareTrapApertureRaw.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ebreak_generated_aperture_round_from_raw
    (i : MacroSchedule.macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (raw : word32)
    (fetched : ST.regstate) (tf : list RamWriteAdapter.SailEvent)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list RamWriteAdapter.SailEvent) :
  ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false 3 (hart_pc h), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  decode32 raw = Some I_EBreak ->
  sail_run handle (Sail.fetch tt)
    (ClockBridge.sample_retirement_state (IrqEquivUpdateFull.sail_mip_before_callback s), memory sys)
    (ST.F_Base raw) (fetched, memory sys) tf ->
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
  intros Hinv Hwait Hnone Hstep Hrequests Hroute Hdecode Hfetch Hexit Hticks Hrun.
  pose proof (scalar_decode32_ebreak_raw_encoding raw Hdecode) as Hraw.
  assert (Hfetch' : sail_run handle (Sail.fetch tt)
      (ClockBridge.sample_retirement_state (IrqEquivUpdateFull.sail_mip_before_callback s), memory sys)
      (ST.F_Base (EcallEbreakEquiv_ActiveMacro.sync_instruction_word EcallEbreakEquiv_ActiveMacro.MachineEbreak)) (fetched, memory sys) tf).
  { rewrite Hraw in Hfetch. exact Hfetch. }
  exact (scalar_exact_board_ebreak_generated_aperture_round
    initial_ram disk sectors i sys sysbody h source_end s event_txns fetched tf
    waiting final final_mem trace
    Hinv Hwait Hnone Hstep Hrequests Hroute Hfetch' Hexit Hticks Hrun).
Qed.

Theorem scalar_exact_board_ecall_generated_aperture_round_from_raw
    (i : MacroSchedule.macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (raw : word32)
    (fetched : ST.regstate) (tf : list RamWriteAdapter.SailEvent)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list RamWriteAdapter.SailEvent) :
  ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  let cause := exception_code (ScalarAccessSourceRoutedEbreakClassifier.scalar_source_ecall_exception h) in
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false cause (Z_to_bv 64 0), HBus event_txns) source_end ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  decode32 raw = Some I_ECall ->
  sail_run handle (Sail.fetch tt)
    (ClockBridge.sample_retirement_state (IrqEquivUpdateFull.sail_mip_before_callback s), memory sys)
    (ST.F_Base raw) (fetched, memory sys) tf ->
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
  intros Hinv Hwait Hnone cause Hstep Hrequests Hroute Hdecode Hfetch Hexit Hticks Hrun.
  pose proof (scalar_decode32_ecall_raw_encoding raw Hdecode) as Hraw.
  assert (Hfetch' : sail_run handle (Sail.fetch tt)
      (ClockBridge.sample_retirement_state (IrqEquivUpdateFull.sail_mip_before_callback s), memory sys)
      (ST.F_Base (EcallEbreakEquiv_ActiveMacro.sync_instruction_word EcallEbreakEquiv_ActiveMacro.MachineEcall)) (fetched, memory sys) tf).
  { rewrite Hraw in Hfetch. exact Hfetch. }
  exact (scalar_exact_board_ecall_generated_aperture_round
    initial_ram disk sectors i sys sysbody h source_end s event_txns fetched tf
    waiting final final_mem trace
    Hinv Hwait Hnone Hstep Hrequests Hroute Hfetch' Hexit Hticks Hrun).
Qed.

End GeneratedSoftwareTrapApertureRaw.
