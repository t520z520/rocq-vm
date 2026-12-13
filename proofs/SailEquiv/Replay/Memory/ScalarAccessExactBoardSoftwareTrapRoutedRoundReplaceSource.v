(** Relabel an exact typed software-trap round with its actual routed
    handwritten fetch and the observed trap cause. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Decode FloatOps Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardRamOutcomeReplaceSource.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchICacheDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceEmptyBufferMacro.

Import ListNotations.
Open Scope Z_scope.

Section SoftwareTrapSourceReplacement.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0%nat).

Theorem scalar_exact_board_ebreak_routed_round_replace_source
    (i : macro_input) (sys sysbody sys1 : SysState) (h h1 source_end : HartState)
    (s s1 : ST.regstate) (waiting : bool) (trace : list SailEvent)
    (canonical : HartMacroObservation)
    (event_txns canonical_txns : list BusTxn) (len : Z) (raw : word32)
    (tlb : TlbState) (canonical_ic : ICacheState) :
  let canonical_end := apply_trap (set_icache (set_tlb h tlb) canonical_ic)
    false 3 (hart_pc h) in
  scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
    sys1 h1 s1 trace canonical ->
  macro_boundary_outcome canonical = HTrap false 3 (hart_pc h) ->
  h1 = canonical_end ->
  len = 4 ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  (forall txns result middle,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns sys middle ->
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\ middle = sys) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some I_EBreak) tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  decode32 raw = Some I_EBreak ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false 3 (hart_pc h), HBus event_txns)
    source_end ->
  bus_txns_step route event_txns sys sysbody ->
  sys_ram sys1 = sys_ram sys ->
  exists actual : HartMacroObservation,
    actual = mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns /\
    h1 = source_end /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) actual h1 (sys_ram sys1) /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 h1 s1 trace actual.
Proof.
  intros canonical_end Hround Hcanonical_outcome Hendpoint Hlen Hpma Hreflect
    Hcoherent Hcanonical_fetch Hcanonical_bus Hdecode Hempty Hstep Hroute Hfinal_ram.
  destruct (scalar_source_ebreak_routed_bus_step_classified
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      0x80000000 0x80000000 h (sys_ram sys) route sys sysbody
      canonical_txns event_txns len raw tlb canonical_ic source_end
      Hpma Hreflect Hcoherent Hcanonical_fetch Hcanonical_bus Hstep Hroute)
    as (actual_ic & Hfetch_actual & Hactual_bus & Hfinish & Hsource_end).
  subst len.
  assert (Hfetch_actual_decoded : fetch_instr_direct cfg h event_txns
      (FetchOk 4 raw (decode32 raw) tlb actual_ic)).
  { rewrite Hdecode. exact Hfetch_actual. }
  assert (Hfetch_canonical_decoded : fetch_instr_direct cfg h canonical_txns
      (FetchOk 4 raw (decode32 raw) tlb canonical_ic)).
  { rewrite Hdecode. exact Hcanonical_fetch. }
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic
      cfg h 0x80000000 0x80000000 (sys_ram sys)
      event_txns raw tlb actual_ic canonical_txns raw tlb canonical_ic
      (sys_ram sys) (sys_ram sys) Hpma Hcoherent
      Hfetch_actual_decoded Hfetch_canonical_decoded Hactual_bus Hcanonical_bus)
    as Hicache.
  subst actual_ic.
  assert (Hbody_sbuf : hart_sbuf source_end = []).
  { rewrite Hsource_end.
    unfold apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hempty. }
  set (actual := mkHartMacroObservation (HTrap false 3 (hart_pc h)) event_txns).
  assert (Hsame : h1 = source_end).
  { rewrite Hendpoint. symmetry. exact Hsource_end. }
  assert (Hactual_macro : hart_labeled_macro_step translate_addr_direct cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) ram_bus h
      (sys_ram sys) actual h1 (sys_ram sys1)).
  { rewrite Hfinal_ram, Hsame.
    exact (scalar_source_empty_buffer_bus_macro ram_bus cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h source_end (sys_ram sys) (sys_ram sys) (HTrap false 3 (hart_pc h)) event_txns
      Hempty Hbody_sbuf Hstep Hactual_bus). }
  assert (Houtcome : macro_boundary_outcome actual = macro_boundary_outcome canonical).
  { unfold actual. simpl. symmetry. exact Hcanonical_outcome. }
  exists actual. split; [reflexivity|].
  split; [exact Hsame|].
  split; [exact Hactual_macro|].
  eapply scalar_exact_board_ram_outcome_replace_source; eauto.
Qed.

Theorem scalar_exact_board_ecall_routed_round_replace_source
    (i : macro_input) (sys sysbody sys1 : SysState) (h h1 source_end : HartState)
    (s s1 : ST.regstate) (waiting : bool) (trace : list SailEvent)
    (canonical : HartMacroObservation)
    (event_txns canonical_txns : list BusTxn) (len : Z) (raw : word32)
    (tlb : TlbState) (canonical_ic : ICacheState) :
  let canonical_end := apply_trap (set_icache (set_tlb h tlb) canonical_ic)
    false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0) in
  scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
    sys1 h1 s1 trace canonical ->
  macro_boundary_outcome canonical = HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0) ->
  h1 = canonical_end ->
  len = 4 ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true) ->
  (forall txns result middle,
    fetch_instr_direct cfg h txns result ->
    bus_txns_step route txns sys middle ->
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\ middle = sys) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk len raw (Some I_ECall) tlb canonical_ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  decode32 raw = Some I_ECall ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) h (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0), HBus event_txns)
    source_end ->
  bus_txns_step route event_txns sys sysbody ->
  sys_ram sys1 = sys_ram sys ->
  exists actual : HartMacroObservation,
    actual = mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns /\
    h1 = source_end /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys) actual h1 (sys_ram sys1) /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting
      sys1 h1 s1 trace actual.
Proof.
  intros canonical_end Hround Hcanonical_outcome Hendpoint Hlen Hpma Hreflect
    Hcoherent Hcanonical_fetch Hcanonical_bus Hdecode Hempty Hstep Hroute Hfinal_ram.
  destruct (scalar_source_ecall_routed_bus_step_classified
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      0x80000000 0x80000000 h (sys_ram sys) route sys sysbody
      canonical_txns event_txns len raw tlb canonical_ic source_end
      Hpma Hreflect Hcoherent Hcanonical_fetch Hcanonical_bus Hstep Hroute)
    as (actual_ic & Hfetch_actual & Hactual_bus & Hfinish & Hsource_end).
  subst len.
  assert (Hfetch_actual_decoded : fetch_instr_direct cfg h event_txns
      (FetchOk 4 raw (decode32 raw) tlb actual_ic)).
  { rewrite Hdecode. exact Hfetch_actual. }
  assert (Hfetch_canonical_decoded : fetch_instr_direct cfg h canonical_txns
      (FetchOk 4 raw (decode32 raw) tlb canonical_ic)).
  { rewrite Hdecode. exact Hcanonical_fetch. }
  pose proof (scalar_source_coherent_base_fetch_icache_deterministic
      cfg h 0x80000000 0x80000000 (sys_ram sys)
      event_txns raw tlb actual_ic canonical_txns raw tlb canonical_ic
      (sys_ram sys) (sys_ram sys) Hpma Hcoherent
      Hfetch_actual_decoded Hfetch_canonical_decoded Hactual_bus Hcanonical_bus)
    as Hicache.
  subst actual_ic.
  assert (Hbody_sbuf : hart_sbuf source_end = []).
  { rewrite Hsource_end.
    unfold apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hempty. }
  set (actual := mkHartMacroObservation (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns).
  assert (Hsame : h1 = source_end).
  { rewrite Hendpoint. symmetry. exact Hsource_end. }
  assert (Hactual_macro : hart_labeled_macro_step translate_addr_direct cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) ram_bus h
      (sys_ram sys) actual h1 (sys_ram sys1)).
  { rewrite Hfinal_ram, Hsame.
    exact (scalar_source_empty_buffer_bus_macro ram_bus cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      h source_end (sys_ram sys) (sys_ram sys) (HTrap false (exception_code (scalar_source_ecall_exception h)) (Z_to_bv 64 0)) event_txns
      Hempty Hbody_sbuf Hstep Hactual_bus). }
  assert (Houtcome : macro_boundary_outcome actual = macro_boundary_outcome canonical).
  { unfold actual. simpl. symmetry. exact Hcanonical_outcome. }
  exists actual. split; [reflexivity|].
  split; [exact Hsame|].
  split; [exact Hactual_macro|].
  eapply scalar_exact_board_ram_outcome_replace_source; eauto.
Qed.

End SoftwareTrapSourceReplacement.
