(** Replace the explicit RAM-aperture premise for observed software traps
    by the lower-bound property of each routed request. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardSoftwareTrapObservedApertureRaw
  ScalarAccessExactBoardObservedCompressedEbreakServedRound
  EcallEbreakEquiv_RvcActiveMacro
  ScalarAccessExactBoardSoftwareTrapBusLowBound
  ScalarAccessSourceRoutedEbreakClassifier
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro SailMacroOutcome
  BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Section ObservedSoftwareTrapLowBound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition low_req_addr (req : BusReq) : paddr :=
  match req with
  | BusLoad a _ _ | BusStore a _ _ | BusAMO a _ _ _ => a
  end.

Theorem scalar_exact_board_ebreak_observed_low_bound_round_from_raw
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
  Forall (fun txn => 0x80000000 <= bv_unsigned (low_req_addr (fst txn))) event_txns ->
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
    waiting = false /\ final_mem = memory sys' /\
    obs = SeqMacroOutcome.mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns /\
    ScalarAccessBoardExactPmaRamOutcomeSchedule.scalar_exact_board_ram_outcome_round
      initial_ram disk sectors i sys h s waiting sys' source_end final trace obs.
Proof.
  intros initial Hinv Hstep Hlow Hroute Hdecode Hobserved Htyped
    Hcompressed Hbits Hexit Hticks Hrun.
  assert (Haperture : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns).
  { eapply scalar_exact_board_software_trap_bus_low_bound_is_ram;
      [exact Hstep | left; reflexivity | exact Hroute | exact Hlow]. }
  exact (scalar_exact_board_ebreak_observed_aperture_round_from_raw
    initial_ram disk sectors i sys sysbody h source_end s event_txns raw
    waiting final final_mem trace fault_priv context fault_pc info
    Hinv Hstep Haperture Hroute Hdecode Hobserved Htyped Hcompressed Hbits
    Hexit Hticks Hrun).
Qed.

Theorem scalar_exact_board_ecall_observed_low_bound_round_from_raw
    (i : MacroSchedule.macro_input) (sys sysbody : SysState)
    (h source_end : HartState) (s : ST.regstate)
    (event_txns : list BusTxn) (raw : word32)
    (waiting : bool) (final : ST.regstate) (final_mem : SailPhysicalMemory)
    (trace : list RamWriteAdapter.SailEvent) fault_priv context fault_pc info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  let cause := exception_code (scalar_source_ecall_exception h) in
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h
    (HTrap false cause (Z_to_bv 64 0), HBus event_txns) source_end ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (low_req_addr (fst txn))) event_txns ->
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
    waiting = false /\ final_mem = memory sys' /\
    obs = SeqMacroOutcome.mkHartMacroObservation
      (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns /\
    ScalarAccessBoardExactPmaRamOutcomeSchedule.scalar_exact_board_ram_outcome_round
      initial_ram disk sectors i sys h s waiting sys' source_end final trace obs.
Proof.
  intros initial Hinv cause Hstep Hlow Hroute Hdecode Hobserved Htyped
    Hcompressed Hbits Hexit Hticks Hrun.
  assert (Hcause : cause = 3 \/ cause = 8 \/ cause = 9 \/ cause = 11).
  { unfold cause, scalar_source_ecall_exception.
    destruct (hart_priv h);
      cbn [scalar_source_ecall_exception exception_code];
      first [left; reflexivity | right; left; reflexivity |
        right; right; left; reflexivity | right; right; right; reflexivity]. }
  assert (Haperture : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns).
  { eapply scalar_exact_board_software_trap_bus_low_bound_is_ram;
      [exact Hstep | exact Hcause | exact Hroute | exact Hlow]. }
  exact (scalar_exact_board_ecall_observed_aperture_round_from_raw
    initial_ram disk sectors i sys sysbody h source_end s event_txns raw
    waiting final final_mem trace fault_priv context fault_pc info
    Hinv Hstep Haperture Hroute Hdecode Hobserved Htyped Hcompressed Hbits
    Hexit Hticks Hrun).
Qed.

Theorem scalar_exact_board_observed_compressed_ebreak_low_bound_served_round
    i sys sysbody h s waiting final final_mem trace fault_priv context fault_pc info
    event_txns source_boundary :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_observation handle (input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = true ->
  ST.instr_info_instbits info = zext32 c_ebreak_half ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (memory sys) waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) false s
    (memory sys) waiting trace (HTrap false 3 (hart_pc h)) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event))
    (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false 3 (hart_pc h), HBus event_txns) source_boundary ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (low_req_addr (fst txn))) event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace
      (mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns).
Proof.
  intros initial Hinv Hexit Htick Htyped Hcompressed Hbits Hrun Hobserved
    Hstep Hroute Hlow.
  assert (Haperture : Forall
      (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true) event_txns).
  { eapply scalar_exact_board_software_trap_bus_low_bound_is_ram;
      [exact Hstep | left; reflexivity | exact Hroute | exact Hlow]. }
  exact (scalar_exact_board_observed_compressed_ebreak_served_round
    initial_ram disk sectors i sys sysbody h s waiting final final_mem trace
    fault_priv context fault_pc info event_txns source_boundary
    Hinv Hexit Htick Htyped Hcompressed Hbits Hrun Hobserved Hstep Hroute Haperture).
Qed.

End ObservedSoftwareTrapLowBound.
