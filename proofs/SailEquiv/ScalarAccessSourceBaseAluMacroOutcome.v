(** Every direct RAM boundary macro for an enabled BaseALU fetch retires. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary
  SeqMacro SeqMacroOutcome ScalarAccessSourceBaseAluBusStepClassifier.

Theorem scalar_source_basealu_macro_retires
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h' : HartState) (final : RamState) (obs : HartMacroObservation)
    (canonical_txns : list BusTxn) (raw : word32)
    (c : BaseALU) (rd : reg_id) (tlb : TlbState) (ic : ICacheState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram obs h' final ->
  macro_boundary_outcome obs = HRetired.
Proof.
  intros Hrange Hcoherent Hwait Hirq Hfetch Hfetch_bus Hmacro.
  destruct Hmacro as [h ram outcome event boundary middle final
    Hempty Haction Hbus Hdrain].
  cbn [macro_boundary_outcome].
  destruct Haction as [h outcome txns boundary Hstep | h irq Hactive Hpending | h Hwaiting].
  - destruct (scalar_source_basealu_bus_step_classified cfg irqs mtime
      base size h ram middle canonical_txns txns raw c rd tlb ic outcome boundary
      Hrange Hcoherent Hempty Hfetch Hfetch_bus Hstep Hbus)
      as (_ & _ & _ & _ & Hretired & _).
    exact Hretired.
  - congruence.
  - congruence.
Qed.
