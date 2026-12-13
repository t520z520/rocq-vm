(** Exact-board routed aperture classification for generated branch and
    upper-immediate source events.  The router trace first yields its RAM
    trace; the source classifier then matches the observed fetch against the
    canonical coherent fetch. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Ast Sv39 IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ICacheBoundary
  ScalarAccessBoardRamRouteAccessInversion
  ScalarAccessSourceRoutedBranchUpperClassifier
  ScalarAccessSourceFetchObservationDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition branch_upper_aperture_board := sail_rva20s64_board_config 0x80000000.
Local Definition branch_upper_aperture_route :=
  bus_route_step branch_upper_aperture_board (MasterHart 0%nat).
Local Definition branch_upper_aperture_ram_bus := ram_bus_step 0x80000000 0x80000000.

Section BranchUpperRoutedApertureClassify.
Context `{FloatOps}.

Local Lemma scalar_branch_upper_aperture_fetch_reflection cfg h ram txns result s1 :
  fetch_instr_direct cfg h txns result ->
  bus_txns_step branch_upper_aperture_ram_bus txns ram s1 ->
  bus_txns_step branch_upper_aperture_ram_bus txns ram ram /\ s1 = ram.
Proof.
  intros Hfetch Hbus.
  pose proof (scalar_source_fetch_ram_preserved cfg h
    0x80000000 0x80000000 txns result ram s1 Hfetch Hbus) as Hsame.
  rewrite Hsame in Hbus. exact (conj Hbus Hsame).
Qed.

Theorem scalar_exact_board_branch_routed_aperture_classified
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (op : BranchOp) (rs1 rs2 : reg_id) (imm : word64)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) canonical_tlb canonical_ic) ->
  bus_txns_step branch_upper_aperture_ram_bus canonical_txns
    (sys_ram sys) (sys_ram sys) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true)
    event_txns ->
  bus_txns_step branch_upper_aperture_route event_txns sys sysbody ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) canonical_tlb actual_ic) /\
    bus_txns_step branch_upper_aperture_ram_bus event_txns
      (sys_ram sys) (sys_ram sys) /\
    sys_ram sysbody = sys_ram sys /\
    boundary = retire_to (set_icache (set_tlb h canonical_tlb) actual_ic)
      (if eval_branch op (read_xreg h rs1) (read_xreg h rs2)
       then bv_add (hart_pc h) imm else bv_add_Z (hart_pc h) len).
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & Hram_frame).
  destruct (scalar_source_branch_routed_bus_step_classified
    cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys)
    branch_upper_aperture_ram_bus (sys_ram sys) rambody canonical_txns event_txns
    len raw op rs1 rs2 imm canonical_tlb canonical_ic boundary
    Hrange (scalar_branch_upper_aperture_fetch_reflection cfg h (sys_ram sys))
    Hcoherent Hcanonical Hcanonical_bus Hstep Hram_event)
    as (actual_ic & Hactual_fetch & Hactual_bus & Hbody_frame & Hboundary).
  rewrite Hbody_frame in Hram_frame.
  exists actual_ic. repeat split; assumption.
Qed.

Theorem scalar_exact_board_upper_routed_aperture_classified
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (h : HartState) (sys sysbody : SysState)
    (canonical_txns event_txns : list BusTxn) (len : Z) (raw : word32)
    (rd : reg_id) (imm : word64) (pc_relative : bool)
    (canonical_tlb : TlbState) (canonical_ic : ICacheState)
    (boundary : HartState) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw
      (Some (if pc_relative then I_AUIPC rd imm else I_LUI rd imm))
      canonical_tlb canonical_ic) ->
  bus_txns_step branch_upper_aperture_ram_bus canonical_txns
    (sys_ram sys) (sys_ram sys) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HRetired, HBus event_txns) boundary ->
  Forall (fun txn => req_in_range 0x80000000 0x80000000 (fst txn) = true)
    event_txns ->
  bus_txns_step branch_upper_aperture_route event_txns sys sysbody ->
  exists actual_ic,
    fetch_instr_direct cfg h event_txns
      (FetchOk len raw
        (Some (if pc_relative then I_AUIPC rd imm else I_LUI rd imm))
        canonical_tlb actual_ic) /\
    bus_txns_step branch_upper_aperture_ram_bus event_txns
      (sys_ram sys) (sys_ram sys) /\
    sys_ram sysbody = sys_ram sys /\
    boundary = retire_to
      (write_xreg (set_icache (set_tlb h canonical_tlb) actual_ic) rd
        (if pc_relative then bv_add (hart_pc h) imm else imm))
      (bv_add_Z (hart_pc h) len).
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hstep Haperture Hroute.
  destruct (scalar_exact_board_ram_routed_access_trace_inverts
    0x80000000 sys sysbody event_txns ltac:(lia) Haperture Hroute)
    as (rambody & Hram_event & Hram_frame).
  destruct (scalar_source_upper_routed_bus_step_classified
    cfg irqs mtime 0x80000000 0x80000000 h (sys_ram sys)
    branch_upper_aperture_ram_bus (sys_ram sys) rambody canonical_txns event_txns
    len raw rd imm pc_relative canonical_tlb canonical_ic boundary
    Hrange (scalar_branch_upper_aperture_fetch_reflection cfg h (sys_ram sys))
    Hcoherent Hcanonical Hcanonical_bus Hstep Hram_event)
    as (actual_ic & Hactual_fetch & Hactual_bus & Hbody_frame & Hboundary).
  rewrite Hbody_frame in Hram_frame.
  exists actual_ic. repeat split; assumption.
Qed.

End BranchUpperRoutedApertureClassify.
