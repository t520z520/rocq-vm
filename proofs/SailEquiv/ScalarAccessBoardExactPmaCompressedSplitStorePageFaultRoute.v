(** * Select the faulting STORE fragment from the whole served page fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailScalarPhysicalBus StoreBuffer ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessWriteRangeServedPageFault ScalarAccessWriteRangeSource ScalarAccessMisalignedRam
  RunnerSailReducedCoverage ScalarAccessBoardRamPma ScalarAccessServedStoreFragmentPma
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_split_store_page_fault_from_source
    h va w first tlb bytes data_bus fault_va final_tlb ram final_ram :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  scalar_compressed_store_split_start h va w = Some first ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
    (StoreFault ExcStorePageFault fault_va [] final_tlb) ->
  bus_txns_step bus data_bus ram final_ram ->
  (exists walk_low,
    data_bus = walk_low /\ fault_va = va /\ final_tlb = tlb /\ final_ram = ram /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransFault ExcStorePageFault) /\
    bus_txns_step bus walk_low ram ram) \/
  (exists pa_low mid_tlb walk_low walk_high,
    let low_bytes := firstn len_low bytes in
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    data_bus = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high /\
    fault_va = va_high /\ final_tlb = mid_tlb /\ final_ram = mid_ram /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault ExcStorePageFault) /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true).
Proof.
  intros cs priv eff width va_high len_low Hgeometry Hstore Hserved.
  destruct (scalar_compressed_store_split_geometry h va w first Hgeometry)
    as (Hpaged & Hwidth & Hsplit).
  assert (Hmisaligned : is_aligned va w = false).
  { unfold scalar_compressed_store_split_start in Hgeometry. cbv beta zeta in Hgeometry.
    destruct (is_aligned va w); [discriminate Hgeometry|reflexivity]. }
  assert (Hlen : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hranges : scalar_virtual_ranges (translation_active cs eff) va w =
    [(va, len_low); (va_high, Z.to_nat (width - first))]).
  { change (translation_active cs eff = true) in Hpaged.
    rewrite Hpaged.
    destruct (sail_scalar_virtual_ranges_agree va true w) as (low & high & Hparts & Hplan).
    fold width in Hsplit, Hparts, Hplan.
    rewrite Hsplit in Hparts. injection Hparts as <- <-.
    assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
    rewrite Hsecond in Hplan. exact Hplan. }
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w bytes data_bus (StoreFault ExcStorePageFault fault_va [] final_tlb)
    eq_refl Hmisaligned) Hstore) as Hwrite.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
    (StoreFault ExcStorePageFault fault_va [] final_tlb)) in Hwrite.
  rewrite Hranges in Hwrite.
  destruct (scalar_two_write_ranges_page_fault_served (vb_ram_base board) (vb_ram_size board)
    cfg cs priv [] tlb va len_low va_high (Z.to_nat (width - first)) bytes data_bus fault_va
    [] final_tlb ram final_ram eq_refl Hwrite Hserved) as
    [(walk_low & Htrace & Hwalk & Hfault & _ & Htlb & Hwalk_served & Hram) |
     (pa_low & attrs & mid_tlb & walk_low & writes_low & sbuf_low & walk_high & low_buffer & mid_ram &
       Htranslate & Hpma & Hallow & Hwrite_low & Hhigh & Htrace & Hfault & _ & Htlb & Hroute)].
  - left. exists walk_low.
    exact (conj Htrace (conj Hfault (conj Htlb (conj Hram (conj Hwalk Hwalk_served))))).
  - right.
    assert (Hmain : pma_mem_type attrs = MainMemory).
    { rewrite Htrace in Hserved.
      pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk_low
        (TransOk pa_low mid_tlb) Htranslate) as Hreads.
      destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board) walk_low
        (writes_low ++ scalar_drain_txns sbuf_low ++ walk_high) ram final_ram Hreads Hserved)
        as [_ Hserved_writes].
      exact (scalar_exact_board_served_store_fragment_is_main_memory 0x80000000 cs eff pa_low len_low
        attrs bytes writes_low sbuf_low (scalar_drain_txns sbuf_low ++ walk_high) ram final_ram
        ltac:(lia) Hpma Hwrite_low Hserved_writes). }
    destruct (runner_sail_main_memory_pma_bounds 0x80000000 0 pa_low (Z.of_nat len_low)
      AccStore false false attrs Hpma Hmain) as (Hlo & Hhi).
    assert (Hwrap : bv_unsigned pa_low + Z.of_nat len_low < bv_modulus 64).
    { change (bv_unsigned pa_low + Z.of_nat len_low < 18446744073709551616). lia. }
    destruct (Hroute Hmain Hlo Hhi Hwrap)
      as (_ & _ & Hbuffer & Hcanonical_trace & Hwalk_low & Hdrain & Hwalk_high & Hfinal_ram).
    assert (Hvalid : paddr_valid pa_low = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa_low < 72057594037927936). lia. }
    destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa_low (Z.of_nat len_low)
      ltac:(lia) ltac:(lia) Hlo Hhi Hvalid) as (_ & Hram_pma & _).
    change (pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some pma_ram_attrs)
      in Hram_pma.
    rewrite Hram_pma in Hpma. injection Hpma as <-.
    set (ram_low := mem_write_bytes ram pa_low (firstn len_low bytes)).
    assert (Hcanonical_drain : bus_txns_step bus (scalar_drain_txns low_buffer) ram ram_low).
    { rewrite Hbuffer. exact (scalar_ram_write_fragment_drains
        (vb_ram_base board) (vb_ram_size board) ram pa_low len_low bytes Hlo Hhi Hwrap). }
    assert (Hram_eq : ram_low = mid_ram).
    { pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
        (scalar_drain_txns low_buffer) [] ram ram_low mid_ram Hcanonical_drain
        ltac:(rewrite app_nil_r; exact Hdrain)) as Hempty.
      now inversion Hempty. }
    exists pa_low, mid_tlb, walk_low, walk_high.
    cbv zeta.
    rewrite Hbuffer in Hcanonical_trace.
    split; [exact Hcanonical_trace|]. split; [exact Hfault|]. split; [exact Htlb|].
    split; [change (final_ram = ram_low); now rewrite Hram_eq|].
    split; [exact Htranslate|]. split; [exact Hwalk_low|]. split; [exact Hhigh|].
    split; [change (bus_txns_step bus walk_high ram_low ram_low); now rewrite Hram_eq|].
    split; [exact Hallow|].
    unfold sail_physical_byte_range. apply bool_decide_true. now split.
Qed.
