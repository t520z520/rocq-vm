From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions list_numbers decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import StoreBuffer.

Import ListNotations.

Fixpoint commit_buffer (m : RamState) (es : list StoreBufEntry) : RamState :=
  match es with
  | [] => m
  | e :: rest => commit_buffer (mem_write_bytes m (sb_addr e) [sb_byte e]) rest
  end.

Lemma low_byte_of_zext b : word_to_le_bytes W1 (zext64 b) = [b].
Proof.
  unfold word_to_le_bytes, zext64.
  rewrite bv_zero_extend_unsigned by lia.
  replace (bv_unsigned b) with (little_endian_to_bv 8 [b]).
  - apply bv_to_little_endian_to_bv. reflexivity.
  - change (Z.lor (bv_unsigned b) 0 = bv_unsigned b).
    apply Z.lor_0_r.
Qed.

Lemma commit_drains_in_ram base size m es :
  Forall (fun e => range_contains base size (sb_addr e) W1 = true) es ->
  bus_txns_step (ram_bus_step base size) (map drain_txn es) m (commit_buffer m es).
Proof.
  intros Hrange. revert m.
  induction Hrange as [|e es Hr _ IH]; intro m; cbn [map commit_buffer].
  - constructor.
  - unfold drain_txn at 1.
    econstructor; [|apply IH].
    pose proof (Ram_Store base size (sb_addr e) W1 (zext64 (sb_byte e)) m Hr) as Hstore.
    cbn beta zeta in Hstore. now rewrite low_byte_of_zext in Hstore.
Qed.

Lemma commit_enqueued_bytes m pa bs :
  commit_buffer m (sbuf_enqueue_bytes_aux pa bs) = mem_write_bytes m pa bs.
Proof.
  revert m pa. induction bs; intros; cbn; auto.
Qed.

Local Lemma enqueued_bytes_in_range base size pa bs :
  (base <= bv_unsigned pa)%Z ->
  (bv_unsigned pa + Z.of_nat (length bs) <= base + size)%Z ->
  (bv_unsigned pa + Z.of_nat (length bs) < bv_modulus 64)%Z ->
  Forall (fun e => range_contains base size (sb_addr e) W1 = true)
    (sbuf_enqueue_bytes_aux pa bs).
Proof.
  revert pa. induction bs as [|b bs IH]; intros pa Hlo Hhi Hwrap.
  - constructor.
  - cbn [length] in Hhi, Hwrap.
    rewrite Nat2Z.inj_succ in Hhi, Hwrap.
    cbn [sbuf_enqueue_bytes_aux]. constructor.
    + unfold range_contains. apply bool_decide_eq_true_2.
      change (base <= bv_unsigned pa /\ bv_unsigned pa + 1 <= base + size)%Z. lia.
    + assert (Hnext : (bv_unsigned (bv_add_Z pa 1) = bv_unsigned pa + 1)%Z).
      { rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity |].
        pose proof (bv_unsigned_in_range 64 pa). lia. }
      apply IH; rewrite Hnext; lia.
Qed.

(* A width-preserving RAM write and the FIFO drains of its byte payload
   produce literally the same byte map. No analogous MMIO lemma is assumed. *)
Theorem ram_store_and_drains_same_memory base size pa w data m :
  range_contains base size pa w = true ->
  (bv_unsigned pa + width_bytes_Z w < bv_modulus 64)%Z ->
  let bs := word_to_le_bytes w data in
  let m' := mem_write_bytes m pa bs in
  ram_bus_step base size (BusStore pa w data) m (BusOk (Z_to_bv 64 0)) m' /\
  bus_txns_step (ram_bus_step base size)
    (map drain_txn (sbuf_enqueue_bytes_aux pa bs)) m m'.
Proof.
  intros Hr Hwrap bs m'. split; [now apply Ram_Store |].
  unfold m'. rewrite <- commit_enqueued_bytes.
  unfold range_contains in Hr. apply bool_decide_eq_true_1 in Hr.
  apply commit_drains_in_ram, enqueued_bytes_in_range.
  all: unfold bs; rewrite ?length_word_to_le_bytes; unfold width_bytes_Z in *; lia.
Qed.
