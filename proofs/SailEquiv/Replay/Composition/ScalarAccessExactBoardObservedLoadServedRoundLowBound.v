(** Match a routed LOAD from the instruction bits of an observed Sail macro. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailMacroOutcome SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailRun ClockBridge MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardSourceFetchTotal BoundaryOutcomeAgreement
  ScalarAccessPointerMask MemComposition StoreBuffer ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetchFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardGeneratedLoadServedRoundLowBound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardRetiredBusLowBound.
From RocqVMProofs.SailEquiv Require Import SailMacroTickResult.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Section ObservedLoadServedLowBound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition req_addr := ScalarAccessExactBoardRetiredBusLowBound.req_addr.

Theorem scalar_exact_board_observed_load_served_round_from_raw_low_bound
    i sys sysbody h s waiting final final_mem trace
    w (signed : bool) (raw : bv 32) (delta : bv 64) rs rd info
    (event_txns : list BusTxn) (source_boundary : HartState) :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  input_exit_wait i = false /\ macro_ticks_once i /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (memory sys) waiting trace HRetired ->
  sail_macro_observation handle (input_step_no i) false initial
    s (memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = raw ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (memory sys) waiting final final_mem trace ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HRetired, HBus event_txns) source_boundary ->
  bus_txns_step route event_txns sys sysbody ->
  Forall (fun txn => 0x80000000 <= bv_unsigned (req_addr (fst txn)))
    event_txns ->
  exists sys1,
    waiting = false /\ final_mem = memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 source_boundary final trace (mkHartMacroObservation HRetired event_txns).
Proof.
  intros initial Hinv Hdecode Hpmm Hadmit Htyped Hcompressed Hbits Hrun Hstep Hroute Hlow.
  destruct Hadmit as (Hexit & Htick & Hretired).
  pose proof (sail_macro_step_preserves_policy_at_result
    handle (input_step_no i) (input_exit_wait i) (input_tick i) (fun _ => true)
    s (memory sys) waiting final final_mem trace (Htick waiting) Hrun) as Hnormalized.
  rewrite Hexit in Hnormalized.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info raw Hinv Hnormalized Hretired Htyped Hcompressed Hbits)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct Hmatching as (_ & _ & _ & Hfetch & _).
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ (proj2 (proj2 Hinv))) as Hempty.
  eapply scalar_exact_board_generated_load_served_round_from_raw_low_bound;
    eassumption.
Qed.

End ObservedLoadServedLowBound.
