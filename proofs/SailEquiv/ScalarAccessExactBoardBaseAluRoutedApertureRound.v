(** Exact-aperture specialization of the routed canonical BaseALU round.
    The route reflection, Machine-mode bare fetch, and no-interrupt facts are
    derived from the exact board aperture and the ready predicate. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart Decode FloatOps Sv39 CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary
  ScalarAccessBoardSourceFetchTotal ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessSourceBoardMacro SeqMacroOutcome BoardMmioTrace
  ScalarAccessExactBoardResetRegisterSuccessorFetch
  ScalarAccessExactBoardBareFetchRouteReflection
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessExactBoardBaseAluRoutedCanonicalRound.

Open Scope Z_scope.

Section RoutedApertureRound.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : stdpp.gmap.gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition route := bus_route_step board (MasterHart 0%nat).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_basealu_routed_aperture_round
    i sys h s waiting hcanonical s1 trace canonical_obs
    txns h' routed (canonical_txns : list BusTxn) (raw : word32)
    (tlb : TlbState) (ic : ICacheState) (c : BaseALU) (rd : reg_id) :
  reset_branch_compute_ready h ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  hart_sbuf h = [] ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step ram_bus canonical_txns (sys_ram sys) (sys_ram sys) ->
  sys_harts sys !! 0%nat = Some h ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting
    (scalar_source_board_tick (scalar_source_board hcanonical sys (sys_ram sys)))
    hcanonical s1 trace canonical_obs ->
  board_hart_step board 0%nat sys h (HBus txns) h' ->
  bus_txns_step route txns sys routed ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting
    (scalar_source_board_tick (scalar_source_board hcanonical sys (sys_ram sys)))
    h' s1 trace (mkHartMacroObservation HRetired txns) /\
  h' = hcanonical /\ routed = sys /\
  sys_ram (scalar_source_board_tick (scalar_source_board hcanonical sys (sys_ram sys))) =
    sys_ram sys /\ board_mmio_trace board txns = [] /\
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys (scalar_source_board_tick (scalar_source_board hcanonical sys (sys_ram sys))).
Proof.
  intros Hready Hcoherent Hempty Hfetch Hbus Hhart Hround Hstep Hroute.
  destruct Hready as [Hwait [Hpriv [Hmie Hlegal]]].
  assert (Hpma_range : forall pa,
      pma_check_access cfg pa W2 AccFetch false false <> None ->
      range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  assert (Hbare : translation_active (hart_csr h)
      (effective_priv (hart_csr h) PrivM AccFetch) = false).
  { reflexivity. }
  assert (Hirq : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hreflect : forall ft fr mid,
      fetch_instr_direct cfg h ft fr ->
      bus_txns_step route ft sys mid ->
      bus_txns_step ram_bus ft (sys_ram sys) (sys_ram sys) /\ mid = sys).
  { intros ft fr mid Hf Hroutef.
    exact (scalar_exact_board_bare_fetch_route_reflect
      0x80000000 cfg h ft fr sys mid ltac:(lia) Hpma_range Hpriv Hbare Hf Hroutef). }
  exact (scalar_exact_board_basealu_routed_canonical_round
    initial_ram disk sectors i sys h s waiting hcanonical s1 trace canonical_obs
    txns h' routed canonical_txns raw tlb ic c rd
    Hreflect Hcoherent Hempty Hwait Hirq Hfetch Hbus Hhart Hround Hstep Hroute).
Qed.

End RoutedApertureRound.
