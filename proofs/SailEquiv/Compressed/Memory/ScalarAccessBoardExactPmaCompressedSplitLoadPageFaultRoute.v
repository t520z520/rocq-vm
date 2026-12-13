(** * Select the faulting page of a served source compressed split LOAD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  ScalarAccessGeometry ScalarAccessMisalignedRam ScalarAccessSourceGeometry
  ScalarAccessReadRangePageFaultTrace ScalarAccessSourceReadRangesReadOnly
  ScalarAccessSourceFetchReadPrefix ScalarAccessReadRangePolicyTrace ScalarAccessServedReadChunkRange
  ScalarAccessBoardExactPmaFragmentRouteFromRamBase ScalarAccessBoardExactPmaSuccessfulReadRamSpan
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_split_load_page_fault_routes_from_source
    h ram va w first data_txns target final_tlb :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let tlb := hart_tlb h in
  let lo := Z.to_nat first in
  let va_high := @add_vec_int 64 va first in
  scalar_compressed_load_split_start h va w = Some first ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_txns
    (LoadFault ExcLoadPageFault target final_tlb) ->
  bus_txns_step bus data_txns ram ram ->
  (exists walk,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault ExcLoadPageFault) /\
    bus_txns_step bus walk ram ram /\
    data_txns = walk /\ target = va /\ final_tlb = tlb) \/
  (exists pa_low mid_tlb walk_low reads_low walk_high,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low lo pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low lo = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high
      (TransFault ExcLoadPageFault) /\
    bus_txns_step bus walk_high ram ram /\
    data_txns = (walk_low ++ reads_low) ++ walk_high /\
    target = va_high /\ final_tlb = mid_tlb).
Proof.
  intros cs priv eff tlb lo va_high Hgeometry Hsource Hbus.
  destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
    as (Hpaged & Hbounds & Hsplit).
  change (translation_active cs eff = true) in Hpaged.
  assert (Hmisaligned : is_aligned va w = false).
  { unfold scalar_compressed_load_split_start in Hgeometry. cbn beta zeta in Hgeometry.
    destruct (is_aligned va w); [discriminate Hgeometry | reflexivity]. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (low & high & Hcomputed & Hplan).
  rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hhigh : (0 <? width_bytes_Z w - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hhigh in Hplan. change (true && true)%bool with true in Hplan.
  apply (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] tlb
    va w data_txns (LoadFault ExcLoadPageFault target final_tlb) eq_refl Hmisaligned)) in Hsource.
  assert (Hsource_plan :
    scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w =
      [(va, lo); (va_high, Z.to_nat (width_bytes_Z w - first))]).
  { change (scalar_virtual_ranges (translation_active cs eff) va w =
      [(va, lo); (va_high, Z.to_nat (width_bytes_Z w - first))]).
    rewrite Hpaged. exact Hplan. }
  rewrite Hsource_plan in Hsource.
  destruct (scalar_two_read_ranges_page_fault_trace cfg cs priv tlb va lo va_high
    (Z.to_nat (width_bytes_Z w - first)) data_txns target final_tlb Hsource)
    as [(walk & Htrace & Hwalk & Htarget & Htlb) |
        (pa_low & attrs & mid_tlb & walk_low & reads_low & bytes_low & walk_high &
          Hlow & Hpma & Hreads_low & Hhigh_walk & Htrace & Htarget & Htlb)].
  - left. exists walk.
    assert (Hwalk_bus : bus_txns_step bus walk ram ram) by (now rewrite <- Htrace).
    exact (conj Hwalk (conj Hwalk_bus (conj Htrace (conj Htarget Htlb)))).
  - right.
    pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hlow) as Hwalk_loads.
    pose proof (scalar_read_chunks_trace_loads _ _ _ _ Hreads_low) as Hreads_loads.
    assert (Hprefix_loads : Forall ram_load_transaction (walk_low ++ reads_low)).
    { now apply Forall_app. }
    rewrite Htrace in Hbus.
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      (walk_low ++ reads_low) walk_high ram ram Hprefix_loads Hbus) as (Hprefix_bus & Hhigh_bus).
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      walk_low reads_low ram ram Hwalk_loads Hprefix_bus) as (Hlow_bus & Hreads_bus).
    assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
    assert (Hwidth : (Z.of_nat (width_bytes w) <= 8)%Z) by (destruct w; cbv [width_bytes]; lia).
    change (0 < first < Z.of_nat (width_bytes w)) in Hbounds.
    assert (Hlen : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
    pose proof (scalar_served_physical_read_in_board_ram 0x80000000 cs eff AccLoad pa_low
      lo attrs [] reads_low bytes_low ram ltac:(lia) Hlen Hreads_low Hreads_bus) as Hcontained.
    assert (Hlow_base : 0x80000000 <= bv_unsigned pa_low).
    { pose proof Hcontained as Hrange.
      change (sail_physical_byte_range 0x80000000 0x80000000 pa_low lo = true) in Hrange.
      unfold sail_physical_byte_range in Hrange.
      apply bool_decide_eq_true_1 in Hrange as [Hlo _]. exact Hlo. }
    pose proof (scalar_exact_board_checked_pma_above_ram_base 0x80000000 0 pa_low
      (Z.of_nat lo) AccLoad false false attrs ltac:(lia) Hlow_base Hpma) as Hattrs.
    subst attrs.
    pose proof (scalar_read_chunks_success_first_denied_none _ _ _ _ Hreads_low) as Hallowed.
    exists pa_low, mid_tlb, walk_low, reads_low, walk_high.
    exact (conj Hlow (conj Hlow_bus (conj Hallowed (conj Hcontained
      (conj Hhigh_walk (conj Hhigh_bus (conj Htrace (conj Htarget Htlb)))))))).
Qed.
