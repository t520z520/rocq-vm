(** Recover the direct source macro from a served board action. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary
  SeqMacro SeqMacroOutcome StoreBuffer ScalarAccessSourceBaseAluRoutedBusStepClassifier
  ScalarAccessBoardSourceFetchTotal.

Import ListNotations.
Open Scope Z_scope.

Section RoutedBaseAluSource.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_basealu_routed_source_macro
    sys h txns h' routed
    (canonical_txns : list BusTxn) (raw : word32)
    (c : BaseALU) (rd : reg_id) (tlb : TlbState) (ic : ICacheState) :
  (forall ft fr mid,
    fetch_instr_direct cfg h ft fr ->
    bus_txns_step route ft sys mid ->
    bus_txns_step ram_bus ft (sys_ram sys) (sys_ram sys) /\ mid = sys) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  board_hart_step board 0%nat sys h (HBus txns) h' ->
  bus_txns_step route txns sys routed ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys)
    (mkHartMacroObservation HRetired txns) h' (sys_ram sys) /\
  routed = sys.
Proof.
  intros Hreflect Hcoherent Hempty Hfetch Hram Hstep Hroute.
  change (hart_step_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HBus txns) h') in Hstep.
  destruct (hart_step_outcome_add translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HBus txns) h' Hstep) as (outcome & Hlabeled).
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains (vb_ram_base board) (vb_ram_size board) pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct (scalar_source_basealu_routed_bus_step_classified cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (vb_ram_base board) (vb_ram_size board) h (sys_ram sys) route sys routed
    canonical_txns txns raw c rd tlb ic outcome h'
    Hrange Hreflect Hcoherent Hempty Hfetch Hram Hlabeled Hroute)
    as (ft & actual_tlb & actual_ic & Hactual & Hactual_ram & Hframe & -> & -> & ->).
  split; [|exact Hframe].
  set (retired := retire_base_alu h c rd actual_tlb actual_ic 4).
  assert (Hretired : hart_sbuf retired = []).
  { unfold retired, retire_base_alu, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro := LabeledMacro translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) HRetired (HBus ft)
    retired (sys_ram sys) (sys_ram sys) Hempty
    (LabeledBoundaryBus translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h HRetired ft retired Hlabeled)
    Hactual_ram).
  assert (Hdrain : bus_txns_step ram_bus (map drain_txn (hart_sbuf retired))
    (sys_ram sys) (sys_ram sys)) by (rewrite Hretired; constructor).
  specialize (Hmacro Hdrain).
  cbn [hart_event_txns] in Hmacro.
  rewrite Hretired, app_nil_r in Hmacro.
  assert (Hnormalize : set_sbuf retired [] = retired).
  { clearbody retired. destruct retired; cbn in Hretired; now subst. }
  now rewrite Hnormalize in Hmacro.
Qed.

End RoutedBaseAluSource.
