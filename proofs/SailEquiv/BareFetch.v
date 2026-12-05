From Stdlib Require Import List ZArith.
From stdpp Require Import base list numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVMProofs.SailEquiv Require Import RamChunks Bitfield.

Import ListNotations.
Open Scope Z_scope.

Definition ram_half (ram : RamState) (pa : paddr) : word16 :=
  bv_extract 0 16 (le_bytes_to_word64 (mem_read_bytes ram pa 2)).

Definition ram_word32 ram pa : word32 :=
  bv_concat 32 (ram_half ram (bv_add_Z pa 2)) (ram_half ram pa).

Local Lemma ram_bytes_payload_range ram pa n :
  0 <= little_endian_to_bv 8 (mem_read_bytes ram pa n) <
    2 ^ (Z.of_nat n * 8).
Proof.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa n)) as H.
  change (length (mem_read_bytes ram pa n)) with
    (@length byte (mem_read_bytes ram pa n)) in H.
  now rewrite length_mem_read_bytes in H.
Qed.

Lemma ram_half_payload ram pc :
  bv_unsigned (ram_half ram pc) = little_endian_to_bv 8 (mem_read_bytes ram pc 2).
Proof.
  unfold ram_half, le_bytes_to_word64. rewrite bv_extract_0_unsigned.
  pose proof (ram_bytes_payload_range ram pc 2) as Hr.
  change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pc 2) < 65536) in Hr.
  rewrite Z_to_bv_small by (change
    (0 <= little_endian_to_bv 8 (mem_read_bytes ram pc 2) < 18446744073709551616); lia).
  exact (bv_wrap_small 16 _ Hr).
Qed.

Lemma little_endian_cons n (b : bv n) bs :
  little_endian_to_bv n (b :: bs) =
    little_endian_to_bv n bs * 2 ^ Z.of_N n + bv_unsigned b.
Proof.
  change (Z.lor (bv_unsigned b)
    (Z.shiftl (little_endian_to_bv n bs) (Z.of_N n)) =
    little_endian_to_bv n bs * 2 ^ Z.of_N n + bv_unsigned b).
  rewrite Z.lor_comm. apply lor_shift_add.
Qed.

(* A legal wide physical fetch and two halfword reads can use the same
   packed little-endian word. The permissions for each remain separate. *)
Lemma ram_word32_wide_payload ram pc :
  ram_word32 ram pc = Z_to_bv 32 (little_endian_to_bv 8 (mem_read_bytes ram pc 4)).
Proof.
  apply bv_eq. unfold ram_word32.
  rewrite (concat_unsigned_add 16 16), !ram_half_payload.
  rewrite Z_to_bv_small by exact (ram_bytes_payload_range ram pc 4).
  change (mem_read_bytes ram pc 4) with (mem_read_bytes ram pc (2 + 2)).
  rewrite (mem_read_bytes_append ram pc 2 2).
  change (bv_add_Z pc 2) with (advance pc 2).
  pose proof (length_mem_read_bytes ram pc 2) as Hlo.
  generalize (mem_read_bytes ram (advance pc 2) 2).
  revert Hlo. generalize (mem_read_bytes ram pc 2).
  intros [|b0 [|b1 [|b2 rest]]] Hlen hi; try discriminate Hlen.
  cbn [app]. rewrite !little_endian_cons.
  replace (2 ^ Z.of_N 8) with 256 by reflexivity.
  replace (2 ^ Z.of_N 16) with 65536 by reflexivity.
  change (little_endian_to_bv 8 hi * 65536 +
    (bv_unsigned b1 * 256 + bv_unsigned b0) =
    (little_endian_to_bv 8 hi * 256 + bv_unsigned b1) * 256 + bv_unsigned b0).
  ring.
Qed.

Lemma ram_word32_not_compressed ram pc :
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3 ->
  is_compressed (ram_half ram pc) = false.
Proof.
  unfold ram_word32, is_compressed.
  rewrite (extract_concat_low 16 16) by lia.
  intros Hlow. now rewrite Hlow.
Qed.

Definition fetch32_txns ram pa : list BusTxn :=
  [ram_read_txn ram RFetch (pa, W2);
   ram_read_txn ram RFetch (bv_add_Z pa 2, W2)].

Lemma fetch32_addressed_bytes ram pc :
  flat_map (read_bytes_of_kind RFetch) (fetch32_txns ram pc) =
  addressed_bytes pc (mem_read_bytes ram pc 4).
Proof.
  change (flat_map (read_bytes_of_kind RFetch)
    (map (ram_read_txn ram RFetch) [(pc, W2); (bv_add_Z pc 2, W2)]) =
    addressed_bytes pc (mem_read_bytes ram pc 4)).
  apply partition_read_bytes_of_kind.
  apply (PartitionMore pc W2 2), (PartitionMore (advance pc 2) W2 0), PartitionDone.
Qed.

Corollary fetch32_wide_same_addressed_bytes ram pc :
  flat_map (read_bytes_of_kind RFetch) [ram_read_txn ram RFetch (pc, W4)] =
  flat_map (read_bytes_of_kind RFetch) (fetch32_txns ram pc).
Proof.
  rewrite fetch32_addressed_bytes.
  change (flat_map (read_bytes_of_kind RFetch) (map (ram_read_txn ram RFetch) [(pc, W4)]) =
    addressed_bytes pc (mem_read_bytes ram pc 4)).
  apply partition_read_bytes_of_kind.
  apply (PartitionMore pc W4 0), PartitionDone.
Qed.

Definition fetch_permission cfg cs priv pa :=
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true /\
  pma_check_access cfg pa W2 AccFetch false false <> None.

Lemma fetch_half_bare cfg cs tlb ic priv pa ram :
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pa ->
  fetch_half cfg cs tlb ic priv pa [ram_read_txn ram RFetch (pa, W2)]
    (HalfOk (ram_half ram pa) tlb (icache_insert_half ic pa (ram_half ram pa))).
Proof.
  intros Hbare [Hpmp Hpma]. eapply FetchHalf_BusOk with (txns := []).
  - now apply Trans_Bare.
  - exact Hpmp.
  - exact Hpma.
Qed.

(* A legal fresh fetch of two halfwords. It does not claim that a cache hit
   also emits these transactions, or that fetch is deterministic. *)
Theorem fetch32_bare_ram_exact_cache cfg h ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pc) = false ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  fetch_permission cfg cs priv hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let ic := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic := icache_insert_half ic hi (ram_half ram hi) in
    fetch_instr cfg h (fetch32_txns ram pc)
      (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size) (fetch32_txns ram pc) ram ram.
Proof.
  intros pc hi cs priv Halign Hword Hbare Hlo Hhi Hrlo Hrhi.
  split.
  - unfold fetch32_txns, ram_word32.
    eapply Fetch_32Ok with
      (txns1 := [ram_read_txn ram RFetch (pc, W2)])
      (txns2 := [ram_read_txn ram RFetch (hi, W2)]);
      [exact Halign | | exact Hword |];
      now apply fetch_half_bare.
  - unfold fetch32_txns. cbn [ram_read_txn].
    econstructor; [now apply Ram_Load |].
    econstructor; [now apply Ram_Load | constructor].
Qed.

(* A legal fresh fetch of two halfwords. It does not claim that a cache hit
   also emits these transactions, or that fetch is deterministic. *)
Theorem fetch32_bare_ram cfg h ram base size :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  is_compressed (ram_half ram pc) = false ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  fetch_permission cfg cs priv hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  exists ic,
    fetch_instr cfg h (fetch32_txns ram pc)
      (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size) (fetch32_txns ram pc) ram ram.
Proof.
  intros pc hi cs priv Halign Hword Hbare Hlo Hhi Hrlo Hrhi.
  destruct (fetch32_bare_ram_exact_cache cfg h ram base size
    Halign Hword Hbare Hlo Hhi Hrlo Hrhi) as [Hfetch Hbus].
  eexists. split; eassumption.
Qed.
