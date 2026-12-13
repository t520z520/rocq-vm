(** * Recover a served cross-page RAM LOAD that raises a source page fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  ScalarAccessGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessReadRangePageFaultTrace ScalarAccessReadRangePolicyTrace
  ScalarAccessSourceFetchReadPrefix ScalarAccessServedReadChunkRange
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaRamRange.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_served_two_fragment_load_page_fault_policy
    sys h s tlb va w data_bus fault_va final_tlb :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let ram := sys_ram sys in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let room := 4096 - bv_unsigned va mod 4096 in
  let va_high := @add_vec_int 64 va room in
  let len_low := Z.to_nat room in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  translation_active cs eff = true ->
  room < width_bytes_Z w ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
    (LoadFault ExcLoadPageFault fault_va final_tlb) ->
  bus_txns_step bus data_bus ram ram ->
  (exists walk_low,
    data_bus = walk_low /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransFault ExcLoadPageFault) /\
    bus_txns_step bus walk_low ram ram /\
    fault_va = va /\ final_tlb = tlb) \/
  (exists pa_low mid_tlb walk_low reads_low loaded_low walk_high,
    data_bus = (walk_low ++ reads_low) ++ walk_high /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    pma_check_range cfg pa_low (Z.of_nat len_low) AccLoad false false = Some pma_ram_attrs /\
    scalar_read_chunks []
      (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs)
      reads_low (inl loaded_low) /\
    bus_txns_step bus reads_low ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa_low len_low = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high
      (TransFault ExcLoadPageFault) /\
    bus_txns_step bus walk_high ram ram /\
    fault_va = va_high /\ final_tlb = mid_tlb).
Proof.
  intros board cfg base size ram bus cs priv eff room va_high len_low
    Hboundary Hpaged Hcross Hsource Hbus.
  assert (Hcross_test : (room <? Z.of_nat (width_bytes w)) = true)
    by (apply Z.ltb_lt; exact Hcross).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, len_low); (va_high, (width_bytes w - len_low)%nat)]).
  { change ((if (translation_active cs eff && (room <? Z.of_nat (width_bytes w)))%bool
      then [(va, len_low); (bv_add_Z va room, (width_bytes w - len_low)%nat)]
      else [(va, width_bytes w)]) =
      [(va, len_low); (va_high, (width_bytes w - len_low)%nat)]).
    rewrite Hpaged, Hcross_test. unfold va_high.
    now rewrite sail_scalar_address_offset. }
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w (translation_active cs eff) Halign) in Hranges.
    discriminate Hranges. }
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w data_bus (LoadFault ExcLoadPageFault fault_va final_tlb) eq_refl Hmisalign)
    Hsource) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) data_bus
    (LoadFault ExcLoadPageFault fault_va final_tlb)) in Hread.
  rewrite Hranges in Hread.
  destruct (scalar_two_read_ranges_page_fault_trace cfg cs priv tlb va len_low va_high
    (width_bytes w - len_low)%nat data_bus fault_va final_tlb Hread) as
    [(walk & Htrace & Hwalk & Hfault & Htlb) |
     (pa_low & attrs & mid_tlb & walk_low & reads_low & loaded_low & walk_high &
       Hwalk & Hpma & Hchunks & Hhigh & Htrace & Hfault & Htlb)].
  - rewrite Htrace in Hbus. left. exists walk.
    exact (conj Htrace (conj Hwalk (conj Hbus (conj Hfault Htlb)))).
  - rewrite Htrace in Hbus.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va
      walk_low (TransOk pa_low mid_tlb) Hwalk) as Hwalk_loads.
    assert (Hprefix_loads : Forall ram_load_transaction (walk_low ++ reads_low)).
    { apply Forall_app. split; [exact Hwalk_loads |].
      eapply Forall_impl; [|exact (scalar_read_chunks_trace_read_only _ _ _ _ Hchunks)].
      intros [req resp] Hreq. destruct req; [exact I | discriminate Hreq | discriminate Hreq]. }
    destruct (scalar_ram_read_prefix base size (walk_low ++ reads_low) walk_high ram ram
      Hprefix_loads Hbus) as (Hprefix & Hhigh_bus).
    destruct (scalar_ram_read_prefix base size walk_low reads_low ram ram
      Hwalk_loads Hprefix) as (Hwalk_bus & Hreads_bus).
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    assert (Hwidth : width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
    assert (Hroom : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    assert (HlenZ : Z.of_nat len_low = room) by (unfold len_low; apply Z2Nat.id; lia).
    assert (Hlen : (1 <= len_low <= 8)%nat).
    { split; apply Nat2Z.inj_le; rewrite HlenZ; lia. }
    assert (Hrange : sail_physical_byte_range base size pa_low len_low = true).
    { eapply scalar_served_physical_read_in_board_ram; eassumption. }
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa_low len_low false
      Hsize Hlen Hrange Htable) as (Hram_pma & _).
    change (pma_check_range cfg pa_low (Z.of_nat len_low) AccLoad false false =
      Some pma_ram_attrs) in Hram_pma.
    rewrite Hram_pma in Hpma. inversion Hpma. subst attrs.
    pose proof (scalar_read_chunks_success_first_denied_none _ _ _ _ Hchunks) as Hallow.
    right. exists pa_low, mid_tlb, walk_low, reads_low, loaded_low, walk_high.
    exact (conj Htrace (conj Hwalk (conj Hwalk_bus (conj Hram_pma (conj Hchunks
      (conj Hreads_bus (conj Hallow (conj Hrange (conj Hhigh (conj Hhigh_bus
      (conj Hfault Htlb))))))))))).
Qed.
