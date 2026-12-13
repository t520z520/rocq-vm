From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.

(** Keep exactly the cached bytes that still agree with committed RAM. *)
Definition icache_coherent_subset (ram : RamState) (ic : ICacheState) : ICacheState :=
  filter (fun entry : paddr * byte => entry.2 = ram_byte ram entry.1) ic.

Lemma icache_coherent_subset_lookup ram ic pa b :
  icache_coherent_subset ram ic !! pa = Some b <->
  ic !! pa = Some b /\ b = ram_byte ram pa.
Proof. unfold icache_coherent_subset. apply map_lookup_filter_Some. Qed.

Lemma icache_coherent_subset_sound ram ic :
  icache_coherent_subset ram ic ⊆ ic /\
  icache_byte_matches_ram ram (icache_coherent_subset ram ic).
Proof.
  split.
  - unfold icache_coherent_subset. apply map_filter_subseteq.
  - intros pa b Hlookup. exact (proj2 (proj1 (icache_coherent_subset_lookup ram ic pa b) Hlookup)).
Qed.

Lemma icache_coherent_subset_maximal ram ic kept :
  kept ⊆ ic ->
  icache_byte_matches_ram ram kept ->
  kept ⊆ icache_coherent_subset ram ic.
Proof.
  intros Hsubset Hcoherent. apply map_subseteq_spec.
  intros pa b Hlookup. apply icache_coherent_subset_lookup.
  split.
  - exact (lookup_weaken _ _ _ _ Hlookup Hsubset).
  - exact (Hcoherent pa b Hlookup).
Qed.
