(** Match independent routed source and generated Sail executions of ECALL. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEcallTypedRoutedConnector.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardRamOutcomeActualRun.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSourceFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFetchRouteReflection.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEcallTypedRound.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
Import ListNotations.
Open Scope Z_scope.

Section EcallActualRoutedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_ecall_actual_routed_round
    i sys h s sysbody source_end event_txns
    fetched t_fetch waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  hart_priv h = PrivM ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0), HBus event_txns)
    source_end ->
  bus_txns_step (bus_route_step board (MasterHart 0%nat)) event_txns sys sysbody ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), mem sys)
    (ST.F_Base (sync_instruction_word MachineEcall)) (fetched, mem sys) t_fetch ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (mem sys) waiting final final_mem trace ->
  exists sys',
    final_mem = mem sys' /\
    waiting = false /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      i sys h s waiting sys' source_end final trace
      (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns).
Proof.
  intros Hinv Hwait Hpriv Hnone Hstep Hroute Hfetch Hexit Htick Hrun.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & Hepc & Hsd & Hmachine & Hvec & _).
  destruct (scalar_exact_board_actual_base_fetch_match_lean
    sys h s (sync_instruction_word MachineEcall) fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & Hmatch & Hsuccess & _).
  assert (Hdecode : decode32 (sync_instruction_word MachineEcall) = Some I_ECall)
    by reflexivity.
  rewrite Hdecode in Hmatch.
  assert (Hpma : forall pa,
      pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  assert (Hreflect : forall ft fr mid,
      fetch_instr_direct cfg h ft fr ->
      bus_txns_step (bus_route_step board (MasterHart 0%nat)) ft sys mid ->
      bus_txns_step (ram_bus_step 0x80000000 0x80000000) ft (sys_ram sys) (sys_ram sys)
      /\ mid = sys).
  { intros ft fr mid Hf Hr.
    exact (scalar_exact_board_bare_fetch_route_reflect
      0x80000000 cfg h ft fr sys mid ltac:(lia) Hpma Hpriv eq_refl Hf Hr). }
  destruct (scalar_exact_board_ecall_typed_routed_round initial_ram disk sectors
    sys h s (input_step_no i) txns tlb ic fetched t_fetch sysbody source_end event_txns
    (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hepc Hsd
    (fun _ => Hmachine) (Hvec (exception_code (scalar_source_ecall_exception h))) Hmatch Hsuccess Hpma Hreflect Hdecode
    (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) Hstep Hroute)
    as (sys' & h' & s' & t' & obs & -> & -> & _ & Hround & _ & Hcandidate).
  destruct (scalar_exact_board_ram_outcome_match_actual_run initial_ram disk sectors
    (ScalarAccessExactBoardEcallTypedRound.ecall_input sys (input_step_no i)) i
    sys h s false sys' source_end s' t'
    (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns)
    waiting final final_mem trace eq_refl (eq_sym Hexit) (eq_sym (Htick false))
    Hround Hcandidate Hrun) as (Hwaiting & _ & Hmem & _ & Hactual).
  exists sys'. exact (conj Hmem (conj Hwaiting Hactual)).
Qed.

End EcallActualRoutedRound.
