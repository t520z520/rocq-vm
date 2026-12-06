(** * Aligned scalar accesses select the legacy singleton source relation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks RamDrain StoreBuffer.

Import ListNotations.

Local Lemma scalar_overlay_empty pa bs : sbuf_overlay_bytes [] pa bs = bs.
Proof. revert pa. induction bs; intro pa; cbn; congruence. Qed.

Local Lemma scalar_aligned_remainder va w :
  is_aligned va w = true -> Z.rem (bv_unsigned va) (width_bytes_Z w) = 0.
Proof.
  unfold is_aligned. intro H. apply bool_decide_eq_true_1 in H.
  rewrite Z.rem_mod_nonneg
    by (pose proof (bv_unsigned_in_range 64 va); destruct w; cbv [width_bytes_Z width_bytes]; lia).
  exact H.
Qed.

(** Aligned requests bypass the scalar-range relation even when the new
    scalar-access policy is enabled.  This lemma exposes the exact legacy
    relation and, crucially, its singleton virtual access. *)
Theorem load_scalar_aligned_legacy translate cfg cs priv sbuf tlb va w txns result :
  is_aligned va w = true ->
  load_scalar_using translate cfg cs priv sbuf tlb va w txns result ->
  load_chunks_using translate cfg cs priv sbuf tlb [(va, w)] txns result.
Proof.
  intros Haligned Hload. unfold load_scalar_using in Hload.
  rewrite Haligned in Hload. rewrite andb_false_r in Hload.
  rewrite split_access_chunks_aligned in Hload.
  - exact Hload.
  - now apply scalar_aligned_remainder.
Qed.

(** Generic translated RAM read: the translation may be a Bare or Sv39 walk.
    The only assumptions after translation are the actual PMP/PMA success
    checks and that the resulting physical transaction lies in this RAM. *)
Theorem load_scalar_aligned_ram_source translate cfg cs priv tlb va pa w tlb'
    (walk : list BusTxn) (ram : RamState) base size attrs :
  is_aligned va w = true ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad = true ->
  pma_check_access cfg pa w AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  range_contains base size pa w = true ->
  let txn := ram_read_txn ram RData (pa, w) in
  load_scalar_using translate cfg cs priv [] tlb va w (walk ++ [txn])
    (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb') /\
  bus_txns_step (ram_bus_step base size) [txn] ram ram.
Proof.
  intros Haligned Htrans Hpmp Hpma Hram Hrange txn.
  split.
  - unfold load_scalar_using.
    rewrite Haligned, andb_false_r.
    rewrite split_access_chunks_aligned.
    + change (load_chunks_using translate cfg cs priv [] tlb [(va, w)]
        (walk ++ [txn]) (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb')).
      rewrite <- (app_nil_r (walk ++ [txn])).
      rewrite <- (app_nil_r (mem_read_bytes ram pa (width_bytes w))).
      eapply LoadChunks_Step with (txns1 := walk ++ [txn]) (txns2 := [])
        (bs1 := mem_read_bytes ram pa (width_bytes w)) (tlb1 := tlb')
        (res2 := LoadOk [] tlb').
      * replace (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb') with
          (LoadOk (sbuf_overlay_bytes [] pa (word_to_le_bytes w
            (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w))))) tlb')
          by (rewrite scalar_overlay_empty, bytes_word_roundtrip;
              [reflexivity | apply length_mem_read_bytes]).
        eapply LoadChunk_RamOk with (attrs := attrs) (txns := walk).
        -- exact Htrans.
        -- exact Hpmp.
        -- exact Hpma.
        -- exact Hram.
      * constructor.
    + now apply scalar_aligned_remainder.
  - cbn [txn ram_read_txn].
    econstructor; [exact (Ram_Load base size pa w RData ram Hrange) | constructor].
Qed.

Theorem store_scalar_aligned_legacy translate cfg cs priv sbuf tlb va w bytes txns result :
  is_aligned va w = true ->
  store_scalar_using translate cfg cs priv sbuf tlb va w bytes txns result ->
  store_chunks_using translate cfg cs priv sbuf tlb [(va, w)] bytes txns result.
Proof.
  intros Haligned Hstore. unfold store_scalar_using in Hstore.
  rewrite Haligned in Hstore. rewrite andb_false_r in Hstore.
  rewrite split_access_chunks_aligned in Hstore.
  - exact Hstore.
  - now apply scalar_aligned_remainder.
Qed.

(** Generic translated RAM store.  The source effect enqueues the exact byte
    sequence and the bus effect is exposed as the corresponding RAM drain. *)
Theorem store_scalar_aligned_ram_source translate cfg cs priv tlb va pa w tlb'
    (walk : list BusTxn) (bytes : list byte) attrs :
  is_aligned va w = true ->
  length bytes = width_bytes w ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true ->
  pma_check_access cfg pa w AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  store_scalar_using translate cfg cs priv [] tlb va w bytes walk
    (StoreOk (sbuf_enqueue_bytes [] pa bytes) tlb').
Proof.
  intros Haligned Hlen Htrans Hpmp Hpma Hram.
  unfold store_scalar_using.
  rewrite Haligned, andb_false_r.
  rewrite split_access_chunks_aligned.
  - change (store_chunks_using translate cfg cs priv [] tlb [(va, w)] bytes walk
      (StoreOk (sbuf_enqueue_bytes [] pa bytes) tlb')).
    rewrite <- (app_nil_r walk).
    eapply StoreChunks_Step with (txns1 := walk) (txns2 := [])
      (sbuf1 := sbuf_enqueue_bytes [] pa bytes) (tlb1 := tlb').
    + rewrite firstn_all2 by lia.
      eapply StoreChunk_RamOk with (attrs := attrs); eassumption.
    + constructor.
  - now apply scalar_aligned_remainder.
Qed.

(** Store payloads produced by RV64 scalar stores have the canonical little
    endian form.  This corollary adds the matching FIFO-drain RAM effect. *)
Theorem store_scalar_aligned_ram_effect translate cfg cs priv tlb va pa w tlb'
    (walk : list BusTxn) (source : word64) attrs base size (ram : RamState) :
  is_aligned va w = true ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true ->
  pma_check_access cfg pa w AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  range_contains base size pa w = true ->
  bv_unsigned pa + width_bytes_Z w < bv_modulus 64 ->
  let bytes := word_to_le_bytes w source in
  let buffer := sbuf_enqueue_bytes [] pa bytes in
  store_scalar_using translate cfg cs priv [] tlb va w bytes walk
    (StoreOk buffer tlb') /\
  bus_txns_step (ram_bus_step base size) (map drain_txn buffer) ram
    (mem_write_bytes ram pa bytes).
Proof.
  intros Haligned Htrans Hpmp Hpma Hram Hrange Hnowrap bytes buffer.
  assert (Hlength : length bytes = width_bytes w).
  { unfold bytes. apply length_word_to_le_bytes. }
  split.
  - unfold buffer. eapply store_scalar_aligned_ram_source; eauto.
  - unfold buffer, bytes, width_bytes_Z in *.
    exact (proj2 (ram_store_and_drains_same_memory base size pa w source ram Hrange Hnowrap)).
Qed.
