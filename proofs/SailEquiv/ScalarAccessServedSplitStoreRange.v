(** * Recover both exact RAM routes from a successful served split STORE *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus RunnerSailReducedCoverage
  ScalarAccessBoardRamPma ScalarAccessSourceFetchReadPrefix ScalarAccessWriteRangeSource
  ScalarAccessWriteRangeSuccessTrace ScalarAccessWriteRangeServedPageFault
  ScalarAccessServedStoreFragmentPma ScalarAccessServedSingleStoreRange.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_served_split_ram_store_ranges ram_size cs priv tlb va_low len_low va_high len_high
    bytes data_bus buffer final_tlb ram data_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccStore in
  0 < ram_size <= 0x80000000 ->
  (0 < len_low)%nat ->
  (0 < len_high)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    [(va_low, len_low); (va_high, len_high)] bytes data_bus (StoreOk buffer final_tlb) ->
  bus_txns_step bus data_bus ram data_ram ->
  buffer <> [] ->
  exists pa_low mid_tlb walk_low pa_high walk_high,
    let low_bytes := firstn len_low bytes in
    let high_bytes := firstn len_high (skipn len_low bytes) in
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs tlb priv AccStore va_low walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa_low len_low = true /\
    sail_physical_byte_range base size pa_high len_high = true /\
    data_bus = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high /\
    buffer = sbuf_enqueue_bytes_aux pa_high high_bytes /\ data_ram = mid_ram.
Proof.
  intros board cfg base size bus eff Hsize Hlen_low Hlen_high Hsource Hbus Hnonempty.
  destruct (scalar_two_write_ranges_success_trace cfg cs priv tlb va_low len_low va_high len_high
    bytes data_bus buffer final_tlb Hsource)
    as (pa_low & attrs & mid_tlb & walk_low & writes & sbuf_low & high_trace & Htrans_low & Hpma &
      Hallowed & Hwrite & Hhigh & Htrace & Hmain_data).
  rewrite Htrace in Hbus.
  pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans_low) as Hread.
  destruct (scalar_ram_read_prefix base size walk_low (writes ++ scalar_drain_txns sbuf_low ++ high_trace)
    ram data_ram Hread Hbus) as (Hwalk_low & Htail).
  pose proof (scalar_exact_board_served_store_fragment_is_main_memory ram_size cs eff pa_low len_low
    attrs bytes writes sbuf_low (scalar_drain_txns sbuf_low ++ high_trace) ram data_ram
    Hlen_low Hpma Hwrite Htail) as Hmain.
  destruct (Hmain_data Hmain) as [-> Hbuffer_low].
  change (sbuf_low = sbuf_enqueue_bytes_aux pa_low (firstn len_low bytes)) in Hbuffer_low.
  subst sbuf_low. cbn [app] in Htail, Htrace.
  destruct (runner_sail_main_memory_pma_bounds ram_size 0 pa_low (Z.of_nat len_low) AccStore false false
    attrs Hpma Hmain) as (Hlo & Hhi).
  assert (Hvalid : paddr_valid pa_low = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa_low < 72057594037927936). lia. }
  assert (Hnowrap : bv_unsigned pa_low + Z.of_nat len_low < bv_modulus 64).
  { change (bv_unsigned pa_low + Z.of_nat len_low < 18446744073709551616). lia. }
  destruct (scalar_sail_board_ram_pma_allows ram_size 0 pa_low (Z.of_nat len_low)
    Hsize ltac:(lia) Hlo Hhi Hvalid) as (_ & Hram_pma & _).
  change (pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some pma_ram_attrs) in Hram_pma.
  rewrite Hram_pma in Hpma. injection Hpma as Hattrs. subst attrs.
  assert (Hrange_low : sail_physical_byte_range base size pa_low len_low = true).
  { unfold sail_physical_byte_range. apply bool_decide_true. now split. }
  set (low_bytes := firstn len_low bytes) in *.
  set (mid_ram := mem_write_bytes ram pa_low low_bytes).
  pose proof (scalar_ram_write_fragment_drains base size ram pa_low len_low bytes Hlo Hhi Hnowrap) as Hdrain.
  change (bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram) in Hdrain.
  pose proof (ram_bus_txns_step_split base size _ high_trace ram mid_ram data_ram Hdrain Htail) as Hhigh_bus.
  destruct (scalar_served_singleton_write_range_from_bus ram_size cs priv mid_tlb va_high len_high
    (skipn len_low bytes) high_trace buffer final_tlb mid_ram data_ram Hsize Hlen_high Hhigh Hhigh_bus
    Hnonempty) as (pa_high & Htrans_high & Hwalk_high & Hbuffer_high & Hallow_high & Hrange_high).
  assert (Hdata_ram : data_ram = mid_ram).
  { assert (Hwhole : bus_txns_step bus (high_trace ++ []) mid_ram data_ram) by now rewrite app_nil_r.
    pose proof (ram_bus_txns_step_split base size high_trace [] mid_ram mid_ram data_ram Hwalk_high Hwhole)
      as Hempty.
    inversion Hempty. reflexivity. }
  exists pa_low, mid_tlb, walk_low, pa_high, high_trace.
  exact (conj Htrans_low (conj Hwalk_low (conj Htrans_high (conj Hwalk_high (conj Hallowed
    (conj Hallow_high (conj Hrange_low (conj Hrange_high (conj Htrace (conj Hbuffer_high Hdata_ram)))))))))).
Qed.
