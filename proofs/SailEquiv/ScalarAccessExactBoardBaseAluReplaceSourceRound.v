(** Replace the source side of a canonical exact-board round
    by an independently supplied direct-RAM BaseALU retirement. *)
From Stdlib Require Import List ZArith Lia.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacro SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessBoardExactPmaRamOutcomeSchedule
  DecodedBaseALU ICacheBoundary ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessSourceBaseAluMacroOutcome
  ScalarAccessSourceBaseAluMacroEndpointDeterminism
  ScalarAccessSourceBaseAluMacroClassifiedCertificate BoardMmioTrace
  ScalarAccessBoardSourceFetchTotal.

Import ListNotations.
Open Scope Z_scope.

Section ReplaceBaseAluSourceRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : stdpp.gmap.gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_basealu_replace_source_round
    i sys h s waiting sys1 hcanonical s1 trace canonical_obs
    (hactual : HartState) (ramactual : RamState) (actual_obs : HartMacroObservation)
    (canonical_txns : list BusTxn) (raw : word32) (tlb : TlbState)
    (ic : ICacheState) (c : BaseALU) (rd : reg_id) :
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 hcanonical s1 trace canonical_obs ->
  hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
    actual_obs hactual ramactual ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sys1 hactual s1 trace actual_obs /\
  ramactual = sys_ram sys1 /\ board_mmio_trace board (macro_bus_trace actual_obs) = [].
Proof.
  intros Hcoherent Hwait Hirq Hfetch Hfetch_bus Hround Hactual_macro.
  assert (Hrange : forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  destruct Hround as [Hcanonical_source Hobserved Hclocked Hboundary Hcontrols].
  assert (Hcanonical_retires : macro_boundary_outcome canonical_obs = HRetired).
  { eapply scalar_source_basealu_macro_retires; eassumption. }
  (* Every source macro has the unique observation constructor; the preceding
     retirement fact fixes its outcome field. *)
  destruct canonical_obs as [canonical_outcome canonical_events].
  cbn [macro_boundary_outcome] in Hcanonical_retires.
  subst canonical_outcome.
  assert (Hactual_retires : macro_boundary_outcome actual_obs = HRetired).
  { eapply scalar_source_basealu_macro_retires; eassumption. }
  destruct actual_obs as [actual_outcome txns].
  cbn [macro_boundary_outcome] in Hactual_retires.
  subst actual_outcome.
  assert (Hendpoints : hcanonical = hactual /\ sys_ram sys1 = ramactual).
  {
    exact (scalar_source_basealu_macro_endpoint_deterministic
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (vb_ram_base board) (vb_ram_size board) h (sys_ram sys)
      hcanonical hactual (sys_ram sys1) ramactual canonical_events txns
      canonical_txns raw tlb ic c rd Hrange Hcoherent Hfetch Hfetch_bus
      Hcanonical_source Hactual_macro).
  }
  destruct Hendpoints as [-> <-].
  assert (Hactual_success : Forall scalar_ram_load_store_success txns).
  {
    destruct (scalar_source_basealu_macro_classified_certificate
      cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (vb_ram_base board) (vb_ram_size board) h (sys_ram sys)
      hactual (sys_ram sys1) txns canonical_txns raw tlb ic c rd
      Hrange Hcoherent Hfetch Hfetch_bus Hactual_macro)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsuccess).
    exact Hsuccess.
  }
  assert (Hactual_routed : scalar_ram_macro_requests board txns).
  {
    exact (scalar_hart_ram_macro_trace_routable board cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h hactual (mkHartMacroObservation HRetired txns)
      (sys_ram sys) (sys_ram sys1) Hactual_success Hactual_macro).
  }
  assert (Hram_range : Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns).
  {
    unfold scalar_ram_macro_requests in Hactual_routed.
    eapply Forall_impl; [|exact Hactual_routed].
    intros t Ht. exact (proj1 Ht).
  }
  split.
  - constructor; [exact Hactual_macro|exact Hobserved|exact Hclocked|
      exact Hboundary|exact Hcontrols].
  - split; [reflexivity|].
    exact (sail_board_ram_traffic_projects_empty 0x80000000 txns Hram_range).
Qed.

End ReplaceBaseAluSourceRound.
