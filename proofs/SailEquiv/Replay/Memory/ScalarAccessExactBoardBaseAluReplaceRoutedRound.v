(** Replace the canonical source action with the retirement served by the board. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39 CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBoardInputs BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBaseAluRoutedSourceMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBaseAluReplaceSourceRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.

Open Scope Z_scope.

Section ReplaceRoutedRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_basealu_replace_routed_round
    i sys h s waiting sys1 hcanonical s1 trace canonical_obs
    txns h' routed (canonical_txns : list BusTxn) (raw : word32)
    (tlb : TlbState) (ic : ICacheState) (c : BaseALU) (rd : reg_id) :
  (forall ft fr mid,
    fetch_instr_direct cfg h ft fr ->
    bus_txns_step route ft sys mid ->
    bus_txns_step ram_bus ft (sys_ram sys) (sys_ram sys) /\ mid = sys) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 hcanonical s1 trace canonical_obs ->
  board_hart_step board 0%nat sys h (HBus txns) h' ->
  bus_txns_step route txns sys routed ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 h' s1 trace (mkHartMacroObservation HRetired txns) /\
  routed = sys /\ sys_ram sys1 = sys_ram sys /\ board_mmio_trace board txns = nil.
Proof.
  intros Hreflect Hcoherent Hempty Hwait Hirq Hfetch Hbus Hround Hstep Hroute.
  destruct (scalar_exact_board_basealu_routed_source_macro
    sys h txns h' routed canonical_txns raw c rd tlb ic
    Hreflect Hcoherent Hempty Hfetch Hbus Hstep Hroute) as (Hsource & Hframe).
  destruct (scalar_exact_board_basealu_replace_source_round initial_ram disk sectors
    i sys h s waiting sys1 hcanonical s1 trace canonical_obs
    h' (sys_ram sys) (mkHartMacroObservation HRetired txns)
    canonical_txns raw tlb ic c rd Hcoherent Hwait Hirq Hfetch Hbus Hround Hsource)
    as (Htyped & Hram & Hmmio).
  exact (conj Htyped (conj Hframe (conj (eq_sym Hram) Hmmio))).
Qed.

End ReplaceRoutedRound.
