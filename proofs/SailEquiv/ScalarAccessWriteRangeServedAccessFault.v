(** * Served source split STORE access faults on the exact RAM bus *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessWriteRangeAccessFaultTrace
  ScalarAccessWriteRangeServedPageFault ScalarAccessSourceFetchReadPrefix
  ScalarAccessServedStoreFragmentPma ScalarAccessWriteRangeSource ScalarAccessBoardRamPma
  ScalarAccessMisalignedRam RamChunks SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require RunnerSailReducedCoverage.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_store_range_access_fault_empty_buffer cfg cs priv tlb va len bytes
    trace fault_va result_sbuf final_tlb :
  scalar_store_range_access_fault cfg cs priv [] tlb va len bytes trace fault_va result_sbuf final_tlb ->
  result_sbuf = [].
Proof. inversion 1; reflexivity. Qed.

(** In the first three cases the entire fragment trace is its translation
    walk. The I/O bus-fault constructor leaves an explicit write residual. *)
Lemma scalar_store_range_access_fault_reads_or_io cfg cs priv sbuf tlb va len bytes
    trace fault_va result_sbuf final_tlb :
  scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes trace fault_va result_sbuf final_tlb ->
  Forall ram_load_transaction trace \/
  exists walk pa attrs fault writes,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs /\
    pma_mem_type attrs = IOMemory /\
    scalar_write_io_chunks
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs)
      (firstn len bytes) writes (Some fault) /\
    trace = walk ++ scalar_drain_txns sbuf ++ writes /\
    fault_va = scalar_fault_address va pa fault /\ result_sbuf = [].
Proof.
  destruct 1 as
    [walk Htranslate
    |walk pa final_tlb Htranslate Hpma
    |walk pa final_tlb attrs fault Htranslate Hpma Hdenied
    |walk pa final_tlb attrs fault writes Htranslate Hpma Hio Hallowed Hwrite].
  - left. exact (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
      (TransFault ExcStoreAccessFault) Htranslate).
  - left. exact (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
      (TransOk pa final_tlb) Htranslate).
  - left. exact (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
      (TransOk pa final_tlb) Htranslate).
  - right. exists walk, pa, attrs, fault, writes. now repeat split.
Qed.

(** The high-fragment route on this bus necessarily has a RAM first
    fragment. Its high transactions run on the committed low bytes.
    A denied I/O write, when present, stays in the corresponding fragment's
    access-fault descriptor. *)
Theorem scalar_exact_board_served_split_store_access_fault ram_size cs priv tlb
    va lo va_high hi bytes trace fault_va result_sbuf final_tlb ram final_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  0 < ram_size <= 0x80000000 ->
  (0 < lo)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo); (va_high, hi)]
    bytes trace (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb) ->
  bus_txns_step bus trace ram final_ram ->
  result_sbuf = [] /\
  (scalar_store_range_access_fault cfg cs priv [] tlb va lo bytes trace fault_va [] final_tlb \/
   exists pa_low mid_tlb walk_low high_trace,
     let low_bytes := firstn lo bytes in
     let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
     let mid_ram := mem_write_bytes ram pa_low low_bytes in
     translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
     pma_check_range cfg pa_low (Z.of_nat lo) AccStore false false = Some pma_ram_attrs /\
     scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low lo pma_ram_attrs) = None /\
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low lo = true /\
     trace = walk_low ++ scalar_drain_txns low_buffer ++ high_trace /\
     bus_txns_step bus walk_low ram ram /\
     bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
     bus_txns_step bus high_trace mid_ram final_ram /\
     scalar_store_range_access_fault cfg cs priv [] mid_tlb va_high hi (skipn lo bytes)
       high_trace fault_va [] final_tlb).
Proof.
  intros board cfg bus eff Hsize Hlo Hsource Hbus.
  destruct (scalar_two_write_ranges_access_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsource)
    as [Hinitial|
      (pa & attrs & mid_tlb & walk & writes & sbuf_low & high_trace &
       Htranslation & Hpma & Hallow & Hwrite & Htrace & Hhigh & Hmain)].
  - pose proof (scalar_store_range_access_fault_empty_buffer _ _ _ _ _ _ _ _ _ _ _ Hinitial)
      as ->.
    now split; [|left].
  - pose proof (scalar_store_range_access_fault_empty_buffer _ _ _ _ _ _ _ _ _ _ _ Hhigh) as ->.
    split; [reflexivity|]. right.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
      (TransOk pa mid_tlb) Htranslation) as Hread_walk.
    assert (Hbus_data : bus_txns_step bus
      (walk ++ writes ++ scalar_drain_txns sbuf_low ++ high_trace) ram final_ram)
      by now rewrite <- Htrace.
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      walk (writes ++ scalar_drain_txns sbuf_low ++ high_trace) ram final_ram Hread_walk Hbus_data)
      as (Hwalk_bus & Hwrites_bus).
    pose proof (scalar_exact_board_served_store_fragment_is_main_memory ram_size cs eff pa lo
      attrs bytes writes sbuf_low (scalar_drain_txns sbuf_low ++ high_trace) ram final_ram
      Hlo Hpma Hwrite Hwrites_bus) as Hattrs.
    destruct (Hmain Hattrs) as (Hnil & Hbuffer & Hramtrace).
    change (sbuf_low = sbuf_enqueue_bytes_aux pa (firstn lo bytes)) in Hbuffer.
    subst writes sbuf_low.
    set (low_buffer := sbuf_enqueue_bytes_aux pa (firstn lo bytes)).
    set (mid_ram := mem_write_bytes ram pa (firstn lo bytes)).
    destruct (RunnerSailReducedCoverage.runner_sail_main_memory_pma_bounds
      ram_size 0 pa (Z.of_nat lo) AccStore false false attrs Hpma Hattrs) as (Hbase & Htop).
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    assert (Hnowrap : bv_unsigned pa + Z.of_nat lo < bv_modulus 64).
    { change (bv_unsigned pa + Z.of_nat lo < 18446744073709551616). lia. }
    destruct (scalar_sail_board_ram_pma_allows ram_size 0 pa (Z.of_nat lo)
      Hsize ltac:(lia) Hbase Htop Hvalid) as (_ & Hram_pma & _).
    change (pma_check_range cfg pa (Z.of_nat lo) AccStore false false = Some pma_ram_attrs) in Hram_pma.
    rewrite Hram_pma in Hpma. injection Hpma as <-.
    pose proof (scalar_ram_write_fragment_drains (vb_ram_base board) (vb_ram_size board)
      ram pa lo bytes Hbase Htop Hnowrap) as Hdrain.
    cbv zeta in Hdrain. fold low_buffer mid_ram in Hdrain.
    change (bus_txns_step bus (scalar_drain_txns low_buffer ++ high_trace) ram final_ram) in Hwrites_bus.
    pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
      (scalar_drain_txns low_buffer) high_trace ram mid_ram final_ram Hdrain Hwrites_bus) as Hhigh_bus.
    exists pa, mid_tlb, walk, high_trace.
    split; [exact Htranslation|]. split; [exact Hram_pma|]. split; [exact Hallow|].
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true).
    { unfold sail_physical_byte_range. apply bool_decide_true. now split. }
    exact (conj Hrange (conj Hramtrace (conj Hwalk_bus (conj Hdrain (conj Hhigh_bus Hhigh))))).
Qed.
