(** Source-only extraction of exact-board RAM STORE routes from the data
    transaction trace produced by the routed aperture classifier. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceServedTranslationWitness ScalarAccessSourceAlignedStoreWitness
  ScalarAccessServedSingleStoreRange ScalarAccessServedSplitStoreRange
  ScalarAccessSourceBoardMacro SailScalarPhysicalBus ScalarAccessMisalignedRam.

Import ListNotations.
Open Scope Z_scope.

Local Definition bridge_board := sail_rva20s64_board_config 0x80000000.
Local Definition bridge_cfg := board_to_platform_cfg bridge_board 0.
Local Definition bridge_bus := ram_bus_step 0x80000000 0x80000000.

(** In the aligned case the source STORE emits only its translation walk.
    Splitting the exact routed bus trace at that walk proves it was read from
    RAM without changing RAM, hence the translation is a served RAM witness. *)
Theorem scalar_source_routed_aligned_store_translation
    cs priv sbuf tlb va w bytes txns buffer tlb' ram final_ram :
  is_aligned va w = true ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns ->
  store_scalar_using translate_addr_direct bridge_cfg cs priv sbuf tlb
    va w bytes txns (StoreOk buffer tlb') ->
  bus_txns_step bridge_bus txns ram final_ram ->
  exists pa walk,
    translate_addr_direct bridge_cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bridge_bus walk ram ram /\
    0x80000000 <= bv_unsigned pa.
Proof.
  intros Haligned Hrequests Hstore Hbus.
  destruct (scalar_source_store_scalar_aligned_ram_witness cs priv sbuf tlb va w bytes txns
    buffer tlb' Haligned Hrequests Hstore)
    as (pa & walk & attrs & Htrans & Hpmp & Hpma & Hmain & Hbuffer & Htxns & Hlo & Hhi).
  subst txns.
  pose proof (scalar_source_translation_only_loads bridge_cfg cs tlb priv AccStore va walk
    (TransOk pa tlb') Htrans) as Hloads.
  assert (Hwhole : bus_txns_step bridge_bus (walk ++ []) ram final_ram)
    by now rewrite app_nil_r.
  destruct (scalar_ram_read_prefix 0x80000000 0x80000000 walk [] ram final_ram Hloads Hwhole)
    as (Hwalk & Hempty).
  exists pa, walk. exact (conj Htrans (conj Hwalk Hlo)).
Qed.

(** A single virtual range is discharged by the existing served singleton
    policy once the exact aperture classifier supplies its RAM bus trace. *)
Theorem scalar_source_routed_single_store_range
    cs priv tlb va w source txns buffer tlb' ram final_ram :
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w =
    [(va, width_bytes w)] ->
  store_scalar_using translate_addr_direct bridge_cfg cs priv [] tlb va w
    (word_to_le_bytes w source) txns (StoreOk buffer tlb') ->
  bus_txns_step bridge_bus txns ram final_ram ->
  buffer <> [] ->
  exists pa,
    translate_addr_direct bridge_cfg cs tlb priv AccStore va txns (TransOk pa tlb') /\
    bus_txns_step bridge_bus txns ram ram /\
    buffer = sbuf_enqueue_bytes_aux pa (word_to_le_bytes w source) /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa
        (width_bytes w) pma_ram_attrs) = None /\
    sail_physical_byte_range 0x80000000 0x80000000 pa (width_bytes w) = true.
Proof.
  intros Hmis Hsingle Hstore Hbus Hnonempty.
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct
    bridge_cfg cs priv [] tlb va w (word_to_le_bytes w source) txns
    (StoreOk buffer tlb') eq_refl Hmis) Hstore) as Hwrite.
  rewrite Hsingle in Hwrite.
  destruct (scalar_served_singleton_write_range_from_bus 0x80000000 cs priv tlb
    va (width_bytes w) (word_to_le_bytes w source) txns buffer tlb' ram final_ram
    ltac:(lia) ltac:(destruct w; cbv [width_bytes]; lia) Hwrite Hbus Hnonempty)
    as (pa & Htranslate & Hwalk & Hbuffer & Hallow & Hrange).
  exists pa. repeat apply conj; try assumption.
  assert (Hlength : width_bytes w = length (word_to_le_bytes w source))
    by now rewrite length_word_to_le_bytes.
  now rewrite Hlength, firstn_all in Hbuffer.
Qed.

(** Two virtual fragments are discharged by the existing split-range proof.
    The route trace retains the exact interleaving of walks and the drain after
    the first fragment. *)
Theorem scalar_source_routed_split_store_ranges
    cs priv tlb va_low len_low va_high len_high bytes data_bus buffer tlb'
    ram data_ram :
  (0 < len_low)%nat ->
  (0 < len_high)%nat ->
  scalar_write_ranges translate_addr_direct bridge_cfg cs priv [] tlb
    [(va_low, len_low); (va_high, len_high)] bytes data_bus (StoreOk buffer tlb') ->
  bus_txns_step bridge_bus data_bus ram data_ram ->
  buffer <> [] ->
  exists pa_low mid_tlb walk_low pa_high walk_high,
    translate_addr_direct bridge_cfg cs tlb priv AccStore va_low walk_low
      (TransOk pa_low mid_tlb) /\
    bus_txns_step bridge_bus walk_low ram ram /\
    translate_addr_direct bridge_cfg cs mid_tlb priv AccStore va_high walk_high
      (TransOk pa_high tlb') /\
    bus_txns_step bridge_bus walk_high (mem_write_bytes ram pa_low
      (firstn len_low bytes)) (mem_write_bytes ram pa_low (firstn len_low bytes)) /\
    sail_physical_byte_range 0x80000000 0x80000000 pa_low len_low = true /\
    sail_physical_byte_range 0x80000000 0x80000000 pa_high len_high = true /\
    data_bus = walk_low ++ scalar_drain_txns
      (sbuf_enqueue_bytes_aux pa_low (firstn len_low bytes)) ++ walk_high /\
    buffer = sbuf_enqueue_bytes_aux pa_high (firstn len_high (skipn len_low bytes)) /\
    data_ram = mem_write_bytes ram pa_low (firstn len_low bytes).
Proof.
  intros Hlenlo Hlenhi Hstore Hbus Hnonempty.
  destruct (scalar_served_split_ram_store_ranges 0x80000000 cs priv tlb va_low len_low
    va_high len_high bytes data_bus buffer tlb' ram data_ram ltac:(lia) Hlenlo Hlenhi
    Hstore Hbus Hnonempty) as (pa_low & mid_tlb & walk_low & pa_high & walk_high &
      Htranslate_low & Hwalk_low & Htranslate_high & Hwalk_high & _ & _ &
      Hrange_low & Hrange_high & Hdata & Hbuffer & Hram).
  exists pa_low, mid_tlb, walk_low, pa_high, walk_high.
  repeat apply conj; assumption.
Qed.
