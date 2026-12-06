(** * Aligned scalar protection failures are source singleton faults *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessAlignedSource
  ScalarAccessAlignedRange.

Import ListNotations.

Lemma scalar_aligned_first_pmp_denied cs eff acc pa w attrs :
  is_aligned pa w = true ->
  pmp_check (csr_pmp cs) eff pa w acc = false ->
  scalar_first_denied (scalar_physical_checks cs eff acc pa (width_bytes w) attrs) = Some pa.
Proof.
  intros Halign Hdenied.
  rewrite ScalarAccessAlignedRange.scalar_aligned_checks_are_single by exact Halign.
  now rewrite Hdenied.
Qed.

Theorem scalar_aligned_load_pmp_denied_source translate cfg cs priv sbuf tlb tlb'
    va pa w walk :
  is_aligned va w = true ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad = false ->
  load_scalar_using translate cfg cs priv sbuf tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb').
Proof.
  intros Halign Htranslate Hdenied.
  unfold load_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
  - apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; [exact Htranslate | now left].
  - now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
Qed.

Theorem scalar_aligned_store_pmp_denied_source translate cfg cs priv sbuf tlb tlb'
    va pa w bytes walk :
  is_aligned va w = true ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = false ->
  store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk
    (StoreFault ExcStoreAccessFault va sbuf tlb').
Proof.
  intros Halign Htranslate Hdenied.
  unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
  - apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Htranslate | now left].
  - now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
Qed.
