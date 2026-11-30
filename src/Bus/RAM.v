From Stdlib Require Import ZArith List Bool Lia.
From stdpp Require Import base numbers bitvector.definitions bitvector.tactics gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast IntArith.

Import ListNotations.
Open Scope Z_scope.

(** * Byte-Granular Physical RAM & Read-Only Boot ROM (DTB)

    Implements the unified [BusSlaveRel] interface and proves the two
    foundational RAM propositions: read purity and the write frame condition. *)

Definition RamState := gmap paddr byte.
Definition RomState := gmap paddr byte.

Definition empty_ram : RamState := ∅.
Definition empty_rom : RomState := ∅.

(** Read [n] little-endian bytes starting at [addr] (uninitialized bytes read 0). *)
Fixpoint mem_read_bytes (m : gmap paddr byte) (addr : paddr) (n : nat) : list byte :=
  match n with
  | O => []
  | S n' =>
      let b := default (Z_to_bv 8 0) (m !! addr) in
      b :: mem_read_bytes m (bv_add_Z addr 1) n'
  end.

(** Write a list of little-endian bytes starting at [addr]. *)
Fixpoint mem_write_bytes (m : gmap paddr byte) (addr : paddr) (bs : list byte) : gmap paddr byte :=
  match bs with
  | [] => m
  | b :: rest => mem_write_bytes (<[addr := b]> m) (bv_add_Z addr 1) rest
  end.

(** Load an initial image (e.g., DTB bytes into Boot ROM or kernel into RAM). *)
Definition load_bytes_at (base : paddr) (bs : list byte) (m : gmap paddr byte) : gmap paddr byte :=
  mem_write_bytes m base bs.

Definition range_contains (base size : Z) (addr : paddr) (w : AccessWidth) : bool :=
  let a := bv_unsigned addr in
  bool_decide (base <= a /\ a + width_bytes_Z w <= base + size).

(** ** RAM Bus Slave Relation (Supports Load, Store, and AMO) *)

Inductive ram_bus_step (base size : Z) : BusSlaveRel RamState :=
| Ram_Load a w k m :
    range_contains base size a w = true ->
    let bs := mem_read_bytes m a (width_bytes w) in
    ram_bus_step base size (BusLoad a w k) m (BusOk (le_bytes_to_word64 bs)) m

| Ram_Store a w d m :
    range_contains base size a w = true ->
    let bs := word_to_le_bytes w d in
    ram_bus_step base size (BusStore a w d) m (BusOk (Z_to_bv 64 0)) (mem_write_bytes m a bs)

| Ram_AMO a w op d m aw :
    range_contains base size a w = true ->
    ((w = W4 /\ aw = AW4) \/ (w = W8 /\ aw = AW8)) ->
    let old_bs := mem_read_bytes m a (width_bytes w) in
    let old_v  := le_bytes_to_word64 old_bs in
    let new_v  := eval_amo aw op old_v d in
    let new_bs := word_to_le_bytes w new_v in
    ram_bus_step base size (BusAMO a w op d) m (BusOk old_v) (mem_write_bytes m a new_bs)

| Ram_OutOfRange req m :
    (match req with
     | BusLoad a w _    => range_contains base size a w = false
     | BusStore a w _   => range_contains base size a w = false
     | BusAMO a w _ _   => range_contains base size a w = false \/ (w <> W4 /\ w <> W8)
     end) ->
    ram_bus_step base size req m BusFault m.

(** ** Read-Only Boot ROM Bus Slave Relation (Holds Reset Vector & Per-Instance DTB) *)

Inductive rom_bus_step (base size : Z) : BusSlaveRel RomState :=
| Rom_Load a w k m :
    range_contains base size a w = true ->
    let bs := mem_read_bytes m a (width_bytes w) in
    rom_bus_step base size (BusLoad a w k) m (BusOk (le_bytes_to_word64 bs)) m

| Rom_Fault req m :
    (match req with
     | BusLoad a w _ => range_contains base size a w = false
     | BusStore _ _ _ | BusAMO _ _ _ _ => True
     end) ->
    rom_bus_step base size req m BusFault m.

(** ** Foundational RAM Propositions: Read Purity & Frame Condition *)

Lemma ram_load_pure base size a w k m v m' :
  ram_bus_step base size (BusLoad a w k) m (BusOk v) m' ->
  m' = m.
Proof.
  intros H. inversion H; subst; reflexivity.
Qed.

Lemma mem_write_bytes_frame m addr bs a' :
  bv_unsigned addr + Z.of_nat (length bs) < bv_modulus 64 ->
  (bv_unsigned a' < bv_unsigned addr \/
   bv_unsigned addr + Z.of_nat (length bs) <= bv_unsigned a') ->
  mem_write_bytes m addr bs !! a' = m !! a'.
Proof.
  revert m addr.
  induction bs as [|b rest IH]; intros m addr Hno_wrap Hout; simpl in *; [reflexivity|].
  assert (Hneq : addr <> a').
  { intros ->. lia. }
  assert (Hnext : bv_unsigned (bv_add_Z addr 1) = bv_unsigned addr + 1).
  { rewrite bv_add_Z_unsigned. unfold bv_wrap.
    rewrite Z.mod_small; [reflexivity|].
    pose proof (bv_unsigned_in_range _ addr). lia. }
  rewrite IH; [|rewrite Hnext; lia|rewrite Hnext; lia].
  rewrite lookup_insert_ne; [reflexivity|exact Hneq].
Qed.

Lemma length_word_to_le_bytes w d :
  length (word_to_le_bytes w d) = width_bytes w.
Proof.
  destruct w; reflexivity.
Qed.

Lemma ram_store_frame base size a w d m v m' a' :
  bv_unsigned a + width_bytes_Z w < bv_modulus 64 ->
  ram_bus_step base size (BusStore a w d) m (BusOk v) m' ->
  (bv_unsigned a' < bv_unsigned a \/
   bv_unsigned a + width_bytes_Z w <= bv_unsigned a') ->
  m' !! a' = m !! a'.
Proof.
  intros Hno_wrap Hstep Hout.
  inversion Hstep; subst.
  apply mem_write_bytes_frame; subst bs; rewrite length_word_to_le_bytes; unfold width_bytes_Z in *; lia.
Qed.
