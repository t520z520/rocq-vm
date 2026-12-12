(** Ticked source-system endpoint determinism for direct RAM BaseALU macros. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.ISA Require Import Ast Decode Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary SeqMacroOutcome ScalarAccessSourceBoardMacro
  ScalarAccessSourceBaseAluMacroEndpointDeterminism.

Section TickedEndpoint.
Context `{FloatOps}.

Theorem scalar_source_basealu_direct_ram_ticked_endpoint_deterministic
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (sys : SysState) (h : HartState) (ram : RamState)
    (h1 h2 : HartState) (ram1 ram2 : RamState)
    (txns1 txns2 canonical_txns : list BusTxn)
    (raw : word32) (tlb : TlbState) (ic : ICacheState)
    (c : BaseALU) (rd : reg_id) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram (mkHartMacroObservation HRetired txns1) h1 ram1 ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram (mkHartMacroObservation HRetired txns2) h2 ram2 ->
  scalar_source_board_tick (scalar_source_board h1 sys ram1) =
  scalar_source_board_tick (scalar_source_board h2 sys ram2).
Proof.
  intros Hrange Hcoherent Hfetch Hbus Hstep1 Hstep2.
  destruct (scalar_source_basealu_macro_endpoint_deterministic
    cfg irqs mtime base size h ram h1 h2 ram1 ram2 txns1 txns2 canonical_txns
    raw tlb ic c rd Hrange Hcoherent Hfetch Hbus Hstep1 Hstep2)
    as [Hh Hram].
  now rewrite Hh, Hram.
Qed.

End TickedEndpoint.
