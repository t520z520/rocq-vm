From Stdlib Require Import List.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary RamDrain StoreBuffer.

Import ListNotations.

(** A byte drain preserves cache/RAM coherence when it either misses every
    cached byte or writes the value already cached there. *)
Lemma icache_byte_matches_ram_write_byte ram ic pa v :
  icache_byte_matches_ram ram ic ->
  (forall q b, ic !! q = Some b -> q <> pa \/ b = v) ->
  icache_byte_matches_ram (mem_write_bytes ram pa [v]) ic.
Proof.
  intros Hcoh Hcompatible q b Hlookup.
  unfold icache_byte_matches_ram in *.
  destruct (decide (q = pa)) as [-> | Hneq].
  - specialize (Hcompatible pa b Hlookup).
    destruct Hcompatible as [Hbad | ->]; [congruence|].
    change (v = default (Z_to_bv 8 0) ((<[pa := v]> ram) !! pa)).
    rewrite (lookup_insert_eq ram pa v). reflexivity.
  - change (b = default (Z_to_bv 8 0) ((<[pa := v]> ram) !! q)).
    rewrite (lookup_insert_ne ram pa q v) by congruence.
    exact (Hcoh q b Hlookup).
Qed.

Definition icache_commit_compatible (ic : ICacheState) (es : list StoreBufEntry) : Prop :=
  Forall (fun e => forall pa b, ic !! pa = Some b ->
    pa <> sb_addr e \/ b = sb_byte e) es.

Theorem icache_byte_matches_ram_commit_buffer ram ic es :
  icache_byte_matches_ram ram ic ->
  icache_commit_compatible ic es ->
  icache_byte_matches_ram (commit_buffer ram es) ic.
Proof.
  intros Hcoh Hcompatible.
  unfold icache_commit_compatible in Hcompatible.
  revert ram Hcoh.
  induction Hcompatible as [|e es He Htail IH]; intros ram Hcoh; cbn [commit_buffer].
  - exact Hcoh.
  - apply IH.
    + eapply icache_byte_matches_ram_write_byte; eassumption.
Qed.

Corollary icache_byte_matches_ram_commit_buffer_disjoint ram ic es :
  icache_byte_matches_ram ram ic ->
  Forall (fun e => forall pa b, ic !! pa = Some b -> pa <> sb_addr e) es ->
  icache_byte_matches_ram (commit_buffer ram es) ic.
Proof.
  intros Hcoh Hdisjoint.
  apply icache_byte_matches_ram_commit_buffer; [exact Hcoh|].
  induction Hdisjoint as [|e es He Htail IH]; constructor.
  - intros pa b Hhit. left. exact (He pa b Hhit).
  - exact IH.
Qed.
