(** Join the generated ECALL round to its routed source event. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardEcallTypedRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSoftwareTrapRoutedRoundReplaceSource.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
Import ListNotations.
Open Scope Z_scope.

Section EcallRoutedConnector.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0%nat).

Theorem scalar_exact_board_ecall_typed_routed_round
    (sys : SysState) (h : HartState) (s : ST.regstate) (n : Z)
    (txns : list BusTxn) (tlb : TlbState) (ic : ICacheState)
    (fetched : ST.regstate) (tf : list SailEvent)
    (sysbody : SysState) (source_end : HartState) (event_txns : list BusTxn) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code (scalar_source_ecall_exception h))))%bool in
   delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
     bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N (exception_code (scalar_source_ecall_exception h))))%bool in
   let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
   bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 (sync_instruction_word MachineEcall) (Some I_ECall) tlb ic)
    (ST.F_Base (sync_instruction_word MachineEcall)) tlb fetched tf ->
  Forall scalar_ram_load_store_success txns ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  (forall fetch_txns result middle,
    fetch_instr_direct cfg h fetch_txns result ->
    bus_txns_step route fetch_txns sys middle ->
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\ middle = sys) ->
  decode32 (sync_instruction_word MachineEcall) = Some I_ECall ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0), HBus event_txns)
    source_end ->
  bus_txns_step route event_txns sys sysbody ->
  exists sys' h' final trace observation,
    observation = mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns /\
    h' = source_end /\
    h' = apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0) /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (ScalarAccessExactBoardEcallTypedRound.ecall_input sys n)
      sys h s false sys' h' final trace observation /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) observation h' (sys_ram sys') /\
    sail_macro_step ScalarAccessExactBoardEcallTypedRound.ecall_handle n false
      (fun _ => true) s (ScalarAccessExactBoardEcallTypedRound.ecall_memory sys)
      false final (ScalarAccessExactBoardEcallTypedRound.ecall_memory sys') trace.
Proof.
  intros Hinv Hwait Hnone Hepc Hsd Hmachine Hvec Hfetch Hsuccess Hpma Hreflect
    Hdecode Hempty Hstep Hroute.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_ecall_typed_ram_round
      initial_ram disk sectors sys h s n txns tlb ic fetched tf
      (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hepc Hsd
      Hmachine Hvec Hfetch Hsuccess)
    as (sys' & h' & final & trace & canonical & Hendpoint & Hsysdef & Hobservation
        & Hround & Hrun).
  subst canonical.
  assert (Hram : sys_ram sys' = sys_ram sys).
  { rewrite Hsysdef. reflexivity. }
  destruct (scalar_exact_board_ecall_routed_round_replace_source
      initial_ram disk sectors
      (ScalarAccessExactBoardEcallTypedRound.ecall_input sys n)
      sys sysbody sys' h h' source_end s final false trace
      (mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) txns)
      event_txns txns 4 (sync_instruction_word MachineEcall) tlb ic
      Hround eq_refl Hendpoint eq_refl Hpma Hreflect Hcoherent
      (proj1 Hfetch) (proj1 (proj2 Hfetch)) Hdecode Hempty Hstep Hroute Hram)
    as (observation & Hobs & Hsame & Hsource & Hround').
  exists sys', h', final, trace, observation.
  split; [exact Hobs|].
  split; [exact Hsame|].
  split; [exact Hendpoint|].
  split; [exact Hround'|].
  split; [exact Hsource|exact Hrun].
Qed.

End EcallRoutedConnector.
