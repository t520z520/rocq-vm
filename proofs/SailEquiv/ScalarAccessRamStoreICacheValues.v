(** * Coherent instruction-cache bytes may be written back unchanged *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_icache_write_compatible (ic : ICacheState) (addr : paddr) (bytes : list byte) : Prop :=
  forall offset value,
    nth_error bytes offset = Some value ->
    forall cached,
      ic !! bv_add_Z addr (Z.of_nat offset) = Some cached -> cached = value.

Lemma scalar_icache_coherent_write_compatible ram ic addr bytes :
  scalar_icache_write_compatible ic addr bytes ->
  icache_byte_matches_ram ram ic ->
  icache_byte_matches_ram (mem_write_bytes ram addr bytes) ic.
Proof.
  revert addr ram.
  induction bytes as [|value rest IH]; intros addr ram Haccept Hcoherent; [exact Hcoherent|].
  cbn [mem_write_bytes]. apply IH.
  - intros offset written Hwritten cached Hcached.
    specialize (Haccept (S offset) written Hwritten cached).
    apply Haccept.
    rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat offset)) with (1 + Z.of_nat offset) by lia.
    now rewrite bv_add_Z_add_l.
  - intros pa cached Hcached.
    change (cached = default (Z_to_bv 8 0) ((<[addr := value]> ram) !! pa)).
    destruct (decide (pa = addr)) as [->|Hother].
    + transitivity value.
      * apply (Haccept O value eq_refl cached). now rewrite bv_add_Z_0.
      * change (default (Z_to_bv 8 0) (Some value) =
          default (Z_to_bv 8 0) ((<[addr := value]> ram) !! addr)).
        refine (f_equal (default (Z_to_bv 8 0)) _).
        symmetry. apply lookup_insert_eq.
    + etransitivity; [exact (Hcoherent pa cached Hcached)|].
      refine (f_equal (default (Z_to_bv 8 0)) _).
      symmetry. apply lookup_insert_ne. congruence.
Qed.

Definition scalar_ram_store_txn_icache_compatible (ic : ICacheState) (txn : BusTxn) : Prop :=
  match txn with
  | (BusStore addr width payload, BusOk _) =>
      scalar_icache_write_compatible ic addr (word_to_le_bytes width payload)
  | (BusAMO _ _ _ _, BusOk _) => False
  | _ => True
  end.

Theorem scalar_ram_store_txns_preserve_icache_from_values base size txns ram final ic :
  bus_txns_step (ram_bus_step base size) txns ram final ->
  icache_byte_matches_ram ram ic ->
  Forall (scalar_ram_store_txn_icache_compatible ic) txns ->
  icache_byte_matches_ram final ic.
Proof.
  intro Hrun.
  induction Hrun as [current|req resp rest current next final Hstep Hrest IH];
    intros Hcoherent Haccept; [exact Hcoherent|].
  inversion Haccept as [|txn tail Hhead Htail]; subst.
  apply IH; [|exact Htail].
  inversion Hstep; subst; try exact Hcoherent.
  - apply scalar_icache_coherent_write_compatible; assumption.
  - exact (False_rect _ Hhead).
Qed.
