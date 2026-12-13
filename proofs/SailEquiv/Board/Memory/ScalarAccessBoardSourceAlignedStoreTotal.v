(** * Classify aligned source STOREs and pair their RAM drains *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks StoreBuffer
  RunnerSailReducedCoverage ScalarAccessAlignedSource ScalarAccessSourceRamTrace
  ScalarAccessSourceTranslationTotal ScalarAccessTranslatedAlignment.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_aligned_store_fault_from_chunk translate cfg cs priv sbuf tlb
    va w bytes walk exc fault_va sbuf' tlb' :
  is_aligned va w = true ->
  length bytes = width_bytes w ->
  store_chunk_using translate cfg cs priv sbuf tlb va w bytes walk
    (StoreFault exc fault_va sbuf' tlb') ->
  store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk (StoreFault exc fault_va sbuf' tlb').
Proof.
  intros Halign Hlength Hchunk. unfold store_scalar_using.
  rewrite Halign, andb_false_r, split_access_chunks_aligned
    by exact (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign).
  apply StoreChunks_Fault.
  rewrite firstn_all2 by lia. exact Hchunk.
Qed.

Theorem scalar_sail_board_source_aligned_store_total ram_size hid cs priv tlb va w source ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w source in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = true ->
  exists walk translated,
    translate_addr_direct cfg cs tlb priv AccStore va walk translated /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    match translated with
    | TransFault exc =>
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
          (StoreFault exc va [] tlb)
    | TransOk pa tlb' =>
        is_aligned pa w = true /\
        (((pmp_check (csr_pmp cs) eff pa w AccStore = false \/
           pma_check_access cfg pa w AccStore false false = None) /\
          store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
            (StoreFault ExcStoreAccessFault va [] tlb')) \/
         (pmp_check (csr_pmp cs) eff pa w AccStore = true /\
          exists attrs, pma_check_access cfg pa w AccStore false false = Some attrs /\
            ((pma_mem_type attrs = MainMemory /\
              range_contains base size pa w = true /\
              let buffer := sbuf_enqueue_bytes [] pa bytes in
              store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
                (StoreOk buffer tlb') /\
              bus_txns_step bus (walk ++ map drain_txn buffer)
                ram (mem_write_bytes ram pa bytes)) \/
             pma_mem_type attrs = IOMemory)))
    end.
Proof.
  intros board cfg base size bus eff bytes Hsize Halign.
  assert (Hlength : length bytes = width_bytes w) by apply length_word_to_le_bytes.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs tlb priv
    AccStore va ram Hsize) as (walk & result & Htrans & Hwalk & Hloads).
  exists walk, result. split; [exact Htrans|]. split; [exact Hwalk|].
  split; [exact Hloads|].
  destruct result as [pa tlb'|exc].
  2: { apply scalar_aligned_store_fault_from_chunk; [exact Halign|exact Hlength|].
       exact (StoreChunk_TransFault translate_addr_direct cfg cs priv [] tlb va w bytes walk exc Htrans). }
  split.
  { exact (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore
      va walk pa tlb' w Htrans Halign). }
  assert (Hfault :
    (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
     pma_check_access cfg pa w AccStore false false = None) ->
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb')).
  { intro Hdenied. apply scalar_aligned_store_fault_from_chunk; [exact Halign|exact Hlength|].
    eapply StoreChunk_PmpPmaFault; [exact Htrans|exact Hdenied]. }
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore) eqn:Hpmp.
  2: { left. split; [now left|]. apply Hfault. left. reflexivity. }
  destruct (pma_check_access cfg pa w AccStore false false) as [attrs|] eqn:Hpma.
  2: { left. split; [now right|]. apply Hfault. right. reflexivity. }
  right. split; [reflexivity|]. exists attrs. split; [reflexivity|].
  destruct (pma_mem_type attrs) eqn:Hmem; [left|now right].
  pose proof (runner_sail_main_memory_pma_bounds ram_size hid pa (width_bytes_Z w)
    AccStore false false attrs Hpma Hmem) as [Hlo Hhi].
  assert (Hrange : range_contains base size pa w = true).
  { change (bool_decide (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) = true).
    apply bool_decide_true. exact (conj Hlo Hhi). }
  assert (Hnowrap : bv_unsigned pa + width_bytes_Z w < bv_modulus 64).
  { change (bv_unsigned pa + width_bytes_Z w < 18446744073709551616). lia. }
  destruct (store_scalar_aligned_ram_effect translate_addr_direct cfg cs priv tlb va pa w tlb'
    walk source attrs base size ram Halign Htrans Hpmp Hpma Hmem Hrange Hnowrap) as [Hstore Hdrain].
  split; [reflexivity|]. split; [exact Hrange|]. split; [exact Hstore|].
  eapply bus_txns_step_append; eassumption.
Qed.
