(** * Determinism of RAM-served direct scalar STOREs for both access plans *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceRamWriteDeterminism
  ScalarAccessSourceIoWriteDeterminism ScalarAccessSourceWriteRangesFullDeterminism
  ScalarAccessGeometry.

Import ListNotations.

Local Lemma scalar_direct_store_chunk_head cfg cs priv sbuf tlb va w bytes txns outcome :
  store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns outcome ->
  exists walk result suffix,
    translate_addr_direct cfg cs tlb priv AccStore va walk result /\
    txns = walk ++ suffix /\
    match result with
    | TransFault exc => suffix = [] /\ outcome = StoreFault exc va sbuf tlb
    | TransOk pa tlb' =>
      match if pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore
            then pma_check_access cfg pa w AccStore false false else None with
      | None => suffix = [] /\ outcome = StoreFault ExcStoreAccessFault va sbuf tlb'
      | Some attrs =>
        match pma_mem_type attrs with
        | MainMemory => suffix = [] /\ outcome = StoreOk (sbuf_enqueue_bytes sbuf pa bytes) tlb'
        | IOMemory => exists reply,
            suffix = [(BusStore pa w (le_bytes_to_word64 bytes), reply)] /\
            outcome = match reply with
                      | BusFault => StoreFault ExcStoreAccessFault va [] tlb'
                      | BusOk _ => StoreOk [] tlb'
                      end
        end
      end
    end.
Proof.
  intro Hchunk.
  inversion Hchunk as [walk exc Hwalk
    | walk pa tlb' eff Hwalk Hdeny
    | walk pa tlb' attrs eff Hwalk Hpmp Hpma Hkind
    | walk pa tlb' attrs reply eff Hwalk Hpmp Hpma Hkind Hempty
    | walk pa tlb' attrs eff Hwalk Hpmp Hpma Hkind Hempty]; subst; cbn beta iota zeta in *.
  - exists txns, (TransFault exc), []. rewrite app_nil_r. repeat split; assumption || reflexivity.
  - exists txns, (TransOk pa tlb'), []. rewrite app_nil_r.
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hdeny. destruct Hdeny as [Hdeny|Hdeny].
    + rewrite Hdeny. now split.
    + destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore);
        rewrite ?Hdeny; now split.
  - exists txns, (TransOk pa tlb'), []. rewrite app_nil_r.
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma, Hkind. now split.
  - exists walk, (TransOk pa tlb'), [(BusStore pa w (le_bytes_to_word64 bytes), BusOk reply)].
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma, Hkind. now exists (BusOk reply).
  - exists walk, (TransOk pa tlb'), [(BusStore pa w (le_bytes_to_word64 bytes), BusFault)].
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma, Hkind. now exists BusFault.
Qed.

Local Lemma scalar_direct_store_chunk_ram_deterministic base size cfg cs priv sbuf tlb va w bytes
    txns1 txns2 outcome1 outcome2 before after1 after2 :
  store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns1 outcome1 ->
  store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ outcome1 = outcome2 /\ after1 = after2.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  destruct (scalar_direct_store_chunk_head _ _ _ _ _ _ _ _ _ _ Hleft)
    as (walk1 & result1 & suffix1 & Hwalk1 & -> & Hview1).
  destruct (scalar_direct_store_chunk_head _ _ _ _ _ _ _ _ _ _ Hright)
    as (walk2 & result2 & suffix2 & Hwalk2 & -> & Hview2).
  destruct (scalar_ram_read_prefix _ _ walk1 suffix1 before after1
    (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk1) Hbus1) as (Hwalk_bus1 & Hsuffix1).
  destruct (scalar_ram_read_prefix _ _ walk2 suffix2 before after2
    (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk2) Hbus2) as (Hwalk_bus2 & Hsuffix2).
  destruct (scalar_source_direct_translation_ram_deterministic base size before cfg cs tlb priv AccStore va
    walk1 result1 walk2 result2 Hwalk1 Hwalk2 Hwalk_bus1 Hwalk_bus2) as (-> & ->).
  destruct result2 as [pa tlb'|exc].
  2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
       split; [reflexivity|]. split; [reflexivity|].
       exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hsuffix1 Hsuffix2). }
  destruct (if pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore
    then pma_check_access cfg pa w AccStore false false else None) as [attrs|].
  2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
       split; [reflexivity|]. split; [reflexivity|].
       exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hsuffix1 Hsuffix2). }
  destruct (pma_mem_type attrs).
  - destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
    split; [reflexivity|]. split; [reflexivity|].
    exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hsuffix1 Hsuffix2).
  - destruct Hview1 as (reply1 & -> & ->).
    destruct Hview2 as (reply2 & -> & ->).
    inversion Hsuffix1 as [|? ? ? ? mid1 ? Hstep1 Htail1]; subst.
    inversion Hsuffix2 as [|? ? ? ? mid2 ? Hstep2 Htail2]; subst.
    destruct (scalar_ram_bus_step_deterministic _ _ _ _ _ _ _ _ Hstep1 Hstep2) as (-> & ->).
    inversion Htail1; inversion Htail2; subst. now repeat split.
Qed.

Local Lemma scalar_direct_store_chunks_head cfg cs priv sbuf tlb va w chunks bytes txns outcome :
  store_chunks_using translate_addr_direct cfg cs priv sbuf tlb ((va, w) :: chunks) bytes txns outcome ->
  exists head result tail,
    store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w (firstn (width_bytes w) bytes) head result /\
    txns = head ++ tail /\
    match result with
    | StoreFault exc target sbuf' tlb' => tail = [] /\ outcome = StoreFault exc target sbuf' tlb'
    | StoreOk sbuf' tlb' =>
        store_chunks_using translate_addr_direct cfg cs priv sbuf' tlb' chunks (skipn (width_bytes w) bytes)
          tail outcome
    end.
Proof.
  intro Hchunks.
  inversion Hchunks as [|buffer cache address width rest data head exc target buffer' cache' n Hhead
    |buffer cache address width rest data head tail buffer' cache' next n Hhead Htail]; subst.
  - exists txns, (StoreFault exc target buffer' cache'), []. rewrite app_nil_r.
    exact (conj Hhead (conj eq_refl (conj eq_refl eq_refl))).
  - exists head, (StoreOk buffer' cache'), tail.
    exact (conj Hhead (conj eq_refl Htail)).
Qed.

Local Lemma scalar_direct_store_chunks_ram_deterministic base size cfg cs priv sbuf tlb chunks bytes
    txns1 txns2 outcome1 outcome2 before after1 after2 :
  store_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks bytes txns1 outcome1 ->
  store_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks bytes txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ outcome1 = outcome2 /\ after1 = after2.
Proof.
  revert sbuf tlb bytes txns1 txns2 outcome1 outcome2 before after1 after2.
  induction chunks as [|[va w] chunks IH]; intros sbuf tlb bytes txns1 txns2 outcome1 outcome2
    before after1 after2 Hleft Hright Hbus1 Hbus2.
  - inversion Hleft; inversion Hright; subst.
    split; [reflexivity|]. split; [reflexivity|].
    exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2).
  - destruct (scalar_direct_store_chunks_head _ _ _ _ _ _ _ _ _ _ _ Hleft)
      as (head1 & result1 & tail1 & Hhead1 & -> & Hview1).
    destruct (scalar_direct_store_chunks_head _ _ _ _ _ _ _ _ _ _ _ Hright)
      as (head2 & result2 & tail2 & Hhead2 & -> & Hview2).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hbus1) as (mid1 & Hhead_bus1 & Htail_bus1).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hbus2) as (mid2 & Hhead_bus2 & Htail_bus2).
    destruct (scalar_direct_store_chunk_ram_deterministic base size cfg cs priv sbuf tlb va w
      (firstn (width_bytes w) bytes) head1 head2 result1 result2 before mid1 mid2
      Hhead1 Hhead2 Hhead_bus1 Hhead_bus2) as (-> & -> & ->).
    destruct result2 as [sbuf' tlb'|exc target sbuf' tlb'].
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
         split; [reflexivity|]. split; [reflexivity|].
         exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Htail_bus1 Htail_bus2). }
    destruct (IH sbuf' tlb' (skipn (width_bytes w) bytes) tail1 tail2 outcome1 outcome2
      mid2 after1 after2 Hview1 Hview2 Htail_bus1 Htail_bus2) as (-> & -> & ->).
    now repeat split.
Qed.

Theorem scalar_direct_store_ram_outcome_deterministic base size cfg cs priv sbuf tlb va w bytes
    txns1 txns2 outcome1 outcome2 before after1 after2 :
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns1 outcome1 ->
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ outcome1 = outcome2 /\ after1 = after2.
Proof.
  unfold store_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
  - apply scalar_direct_write_ranges_ram_outcome_deterministic.
  - apply scalar_direct_store_chunks_ram_deterministic.
Qed.
