(** * Reproducing direct scalar accesses with a relaxed TLB *)
From Stdlib Require Import List Bool.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedFetch.

Definition load_result_tlb (result : MemLoadRes) : TlbState :=
  match result with
  | LoadOk _ tlb | LoadFault _ _ tlb => tlb
  end.

Definition load_result_with_tlb (result : MemLoadRes) (tlb : TlbState) : MemLoadRes :=
  match result with
  | LoadOk bytes _ => LoadOk bytes tlb
  | LoadFault exc va _ => LoadFault exc va tlb
  end.

Definition store_result_tlb (result : MemStoreRes) : TlbState :=
  match result with
  | StoreOk _ tlb | StoreFault _ _ _ tlb => tlb
  end.

Definition store_result_with_tlb (result : MemStoreRes) (tlb : TlbState) : MemStoreRes :=
  match result with
  | StoreOk sbuf _ => StoreOk sbuf tlb
  | StoreFault exc va sbuf _ => StoreFault exc va sbuf tlb
  end.

Local Ltac scalar_relax_translation Hsubset :=
  match goal with
  | Hdirect : translate_addr_direct _ _ _ _ _ _ _ (TransOk _ _) |- _ =>
      let next := fresh "relaxed_next" in
      let Htrans := fresh "Hrelaxed_translation" in
      let Hnext := fresh "Hnext_subset" in
      destruct (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset Hdirect)
        as (next & Htrans & Hnext)
  end.

Local Ltac scalar_relax_translation_fault Hsubset :=
  match goal with
  | Hdirect : translate_addr_direct _ _ _ _ _ _ _ (TransFault _) |- _ =>
      exact (direct_translation_in_relaxed_cache _ _ _ _ _ _ _ _ _ Hsubset Hdirect)
  end.

Lemma direct_load_chunk_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache va w txns result :
  exact_cache ⊆ relaxed_cache ->
  load_chunk_using translate_addr_direct cfg cs priv sbuf exact_cache va w txns result ->
  exists relaxed_after,
    load_chunk_using translate_addr cfg cs priv sbuf relaxed_cache va w txns
      (load_result_with_tlb result relaxed_after) /\
    load_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. destruct Hrun.
  1: { exists relaxed_cache. split; [apply LoadChunk_TransFault; scalar_relax_translation_fault Hsubset|exact Hsubset]. }
  all: scalar_relax_translation Hsubset; exists relaxed_next; split; [|exact Hnext_subset].
  all: first [eapply LoadChunk_PmpPmaFault; eassumption
             | eapply LoadChunk_RamOk; eassumption
             | eapply LoadChunk_IoOk; eassumption
             | eapply LoadChunk_BusFault; eassumption].
Qed.

Lemma direct_store_chunk_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache va w bytes txns result :
  exact_cache ⊆ relaxed_cache ->
  store_chunk_using translate_addr_direct cfg cs priv sbuf exact_cache va w bytes txns result ->
  exists relaxed_after,
    store_chunk_using translate_addr cfg cs priv sbuf relaxed_cache va w bytes txns
      (store_result_with_tlb result relaxed_after) /\
    store_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. destruct Hrun.
  1: { exists relaxed_cache. split; [apply StoreChunk_TransFault; scalar_relax_translation_fault Hsubset|exact Hsubset]. }
  all: scalar_relax_translation Hsubset; exists relaxed_next; split; [|exact Hnext_subset].
  all: first [eapply StoreChunk_PmpPmaFault; eassumption
             | eapply StoreChunk_RamOk; eassumption
             | eapply StoreChunk_IoOk; eassumption
             | eapply StoreChunk_IoBusFault; eassumption].
Qed.

Theorem direct_load_chunks_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache chunks txns result :
  exact_cache ⊆ relaxed_cache ->
  load_chunks_using translate_addr_direct cfg cs priv sbuf exact_cache chunks txns result ->
  exists relaxed_after,
    load_chunks_using translate_addr cfg cs priv sbuf relaxed_cache chunks txns
      (load_result_with_tlb result relaxed_after) /\
    load_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. revert relaxed_cache Hsubset.
  induction Hrun; intros relaxed_cache Hsubset.
  - exists relaxed_cache. split; [constructor|exact Hsubset].
  - match goal with
    | Hchunk : load_chunk_using translate_addr_direct _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (direct_load_chunk_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ Hsubset Hchunk)
          as (relaxed_after & Hrelaxed & Hafter)
    end.
    exists relaxed_after. split; [now apply LoadChunks_Fault|exact Hafter].
  - match goal with
    | Hchunk : load_chunk_using translate_addr_direct _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (direct_load_chunk_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ Hsubset Hchunk)
          as (relaxed_mid & Hrelaxed & Hmid)
    end.
    destruct (IHHrun relaxed_mid Hmid) as (relaxed_after & Htail & Hafter).
    exists relaxed_after. split; [|destruct res2; exact Hafter].
    destruct res2 as [tail_bytes tail_tlb|exc va_tail tail_tlb].
    + eapply LoadChunks_Step with (res2 := LoadOk tail_bytes relaxed_after); eassumption.
    + eapply LoadChunks_Step with (res2 := LoadFault exc va_tail relaxed_after); eassumption.
Qed.

Theorem direct_store_chunks_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache chunks bytes txns result :
  exact_cache ⊆ relaxed_cache ->
  store_chunks_using translate_addr_direct cfg cs priv sbuf exact_cache chunks bytes txns result ->
  exists relaxed_after,
    store_chunks_using translate_addr cfg cs priv sbuf relaxed_cache chunks bytes txns
      (store_result_with_tlb result relaxed_after) /\
    store_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. revert relaxed_cache Hsubset.
  induction Hrun; intros relaxed_cache Hsubset.
  - exists relaxed_cache. split; [constructor|exact Hsubset].
  - match goal with
    | Hchunk : store_chunk_using translate_addr_direct _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (direct_store_chunk_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ _ Hsubset Hchunk)
          as (relaxed_after & Hrelaxed & Hafter)
    end.
    exists relaxed_after. split; [now apply StoreChunks_Fault|exact Hafter].
  - match goal with
    | Hchunk : store_chunk_using translate_addr_direct _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (direct_store_chunk_in_relaxed_cache _ _ _ _ _ _ _ _ _ _ _ Hsubset Hchunk)
          as (relaxed_mid & Hrelaxed & Hmid)
    end.
    destruct (IHHrun relaxed_mid Hmid) as (relaxed_after & Htail & Hafter).
    exists relaxed_after. split; [eapply StoreChunks_Step; eassumption|exact Hafter].
Qed.

Theorem direct_scalar_read_ranges_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache
    ranges txns result :
  exact_cache ⊆ relaxed_cache ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf exact_cache ranges txns result ->
  exists relaxed_after,
    scalar_read_ranges translate_addr cfg cs priv sbuf relaxed_cache ranges txns
      (load_result_with_tlb result relaxed_after) /\
    load_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. revert relaxed_cache Hsubset.
  induction Hrun; intros relaxed_cache Hsubset.
  - exists relaxed_cache. split; [constructor|exact Hsubset].
  - exists relaxed_cache. split;
      [apply ScalarReadRangesTranslationFault; scalar_relax_translation_fault Hsubset|exact Hsubset].
  - scalar_relax_translation Hsubset. exists relaxed_next.
    split; [eapply ScalarReadRangesPmaFault; eassumption|exact Hnext_subset].
  - scalar_relax_translation Hsubset. exists relaxed_next.
    split; [eapply ScalarReadRangesAccessFault; eassumption|exact Hnext_subset].
  - scalar_relax_translation Hsubset.
    destruct (IHHrun relaxed_next Hnext_subset) as (relaxed_after & Htail & Hafter).
    exists relaxed_after. split; [|destruct result; exact Hafter].
    destruct result as [tail_bytes tail_tlb|exc va_tail tail_tlb].
    + eapply ScalarReadRangesNext with (result := LoadOk tail_bytes relaxed_after); eassumption.
    + eapply ScalarReadRangesNext with (result := LoadFault exc va_tail relaxed_after); eassumption.
Qed.

Theorem direct_scalar_write_ranges_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache
    ranges bytes txns result :
  exact_cache ⊆ relaxed_cache ->
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf exact_cache ranges bytes txns result ->
  exists relaxed_after,
    scalar_write_ranges translate_addr cfg cs priv sbuf relaxed_cache ranges bytes txns
      (store_result_with_tlb result relaxed_after) /\
    store_result_tlb result ⊆ relaxed_after.
Proof.
  intros Hsubset Hrun. revert relaxed_cache Hsubset.
  induction Hrun; intros relaxed_cache Hsubset.
  - exists relaxed_cache. split; [constructor|exact Hsubset].
  - exists relaxed_cache. split;
      [apply ScalarWriteRangesTranslationFault; scalar_relax_translation_fault Hsubset|exact Hsubset].
  - scalar_relax_translation Hsubset. exists relaxed_next.
    split; [eapply ScalarWriteRangesPmaFault; eassumption|exact Hnext_subset].
  - scalar_relax_translation Hsubset. exists relaxed_next.
    split; [eapply ScalarWriteRangesPmpFault; eassumption|exact Hnext_subset].
  - scalar_relax_translation Hsubset. exists relaxed_next.
    split; [eapply ScalarWriteRangesBusFault; eassumption|exact Hnext_subset].
  - scalar_relax_translation Hsubset.
    destruct (IHHrun relaxed_next Hnext_subset) as (relaxed_after & Htail & Hafter).
    exists relaxed_after. split; [eapply ScalarWriteRangesNext; eassumption | exact Hafter].
Qed.

Theorem direct_load_scalar_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache va w txns result :
  exact_cache ⊆ relaxed_cache ->
  load_scalar_using translate_addr_direct cfg cs priv sbuf exact_cache va w txns result ->
  exists relaxed_after,
    load_scalar_using translate_addr cfg cs priv sbuf relaxed_cache va w txns
      (load_result_with_tlb result relaxed_after) /\
    load_result_tlb result ⊆ relaxed_after.
Proof.
  unfold load_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool;
    [apply direct_scalar_read_ranges_in_relaxed_cache | apply direct_load_chunks_in_relaxed_cache].
Qed.

Theorem direct_store_scalar_in_relaxed_cache cfg cs priv sbuf exact_cache relaxed_cache va w bytes txns result :
  exact_cache ⊆ relaxed_cache ->
  store_scalar_using translate_addr_direct cfg cs priv sbuf exact_cache va w bytes txns result ->
  exists relaxed_after,
    store_scalar_using translate_addr cfg cs priv sbuf relaxed_cache va w bytes txns
      (store_result_with_tlb result relaxed_after) /\
    store_result_tlb result ⊆ relaxed_after.
Proof.
  unfold store_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool;
    [apply direct_scalar_write_ranges_in_relaxed_cache | apply direct_store_chunks_in_relaxed_cache].
Qed.
