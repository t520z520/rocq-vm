From Stdlib Require Import List ZArith Program.Equality.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome ICacheBoundary
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceRetiredStepFetchPrefix.

Import ListNotations.

(** Invert a retired macro down to its instruction fetch.  The source-step
    projection identifies fetch transactions as the leading part of the bus
    event; the read-only prefix lemma then recovers a complete RAM route for
    that fetch even when the instruction appended data transactions. *)
Theorem scalar_source_labeled_macro_fetch_prefix
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h' : HartState) (final : RamState) (macro_txns : list BusTxn) :
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns) h' final ->
  exists fetch_txns observed suffix middle,
    fetch_instr_direct cfg h fetch_txns observed /\
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\
    bus_txns_step (ram_bus_step base size) suffix ram middle.
Proof.
  intro Hmacro.
  dependent destruction Hmacro.
  match goal with
  | Haction : hart_labeled_boundary_action translate_addr_direct ?cfg0 ?irqs0 ?mtime0
        ?h0 HRetired ?event ?h1 |- _ => dependent destruction Haction
  end.
  all: try solve [unfold waiting_wfi_outcome in *;
    repeat match goal with H : context[if ?b then _ else _] |- _ => destruct b eqn:? in H end; discriminate].
  match goal with
  | Hstep : hart_step_using translate_addr_direct
      (HartOutcome * HartEvent)%type _ ?cfg0 ?irqs0 ?mtime0 ?h0
      (HRetired, HBus ?event_txns) ?h1,
    Hbus : bus_txns_step (ram_bus_step ?base0 ?size0)
      (hart_event_txns (HBus ?event_txns)) ?ram0 ?middle |- _ =>
      cbn [hart_event_txns] in Hbus;
      destruct (scalar_source_retired_step_fetch_prefix cfg0 irqs0 mtime0 h0
        event_txns h1 Hstep)
        as (fetch_txns & observed & suffix & Hfetch & Hevent & Hloads);
      rewrite Hevent in Hbus;
      destruct (scalar_ram_read_prefix base0 size0 fetch_txns suffix ram0 middle
        Hloads Hbus) as [Hfetch_bus Hsuffix_bus];
      exists fetch_txns, observed, suffix, middle;
      repeat split; assumption
  end.
Qed.

(** The fetch identified above agrees with any independently served canonical
    fetch from the same coherent initial cache and RAM.  This equality
    includes successful length, raw bits, decoded instruction and final TLB;
    thus it distinguishes a 32-bit instruction from a compressed fetch. *)
Theorem scalar_source_labeled_macro_fetch_matches
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h' : HartState) (final : RamState) (macro_txns canonical_txns : list BusTxn)
    (canonical : FetchResult) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns canonical ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns) h' final ->
  exists fetch_txns observed,
    fetch_instr_direct cfg h fetch_txns observed /\
    scalar_source_fetch_observation observed =
      scalar_source_fetch_observation canonical.
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hmacro.
  destruct (scalar_source_labeled_macro_fetch_prefix cfg irqs mtime base size h ram h'
    final macro_txns Hmacro)
    as (fetch_txns & observed & suffix & middle & Hfetch & Hfetch_bus & _).
  exists fetch_txns, observed. repeat split; try assumption.
  eapply scalar_source_coherent_fetch_observation_deterministic;
    eassumption.
Qed.
