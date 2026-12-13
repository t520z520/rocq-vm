From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.

Import ListNotations.

Definition advance (pa : paddr) (n : nat) := bv_add_Z pa (Z.of_nat n).

(* Addresses concatenate modulo the physical address width. Callers still
   need bus range and protection premises; contiguity grants no permissions. *)
Inductive access_partition : paddr -> nat -> list (paddr * AccessWidth) -> Prop :=
| PartitionDone pa : access_partition pa 0 []
| PartitionMore pa w n chunks :
    access_partition (advance pa (width_bytes w)) n chunks ->
    access_partition pa (width_bytes w + n) ((pa, w) :: chunks).

Local Lemma max_width_size a rem :
  (0 < rem)%nat ->
  (0 < width_bytes (max_aligned_width a rem) <= rem)%nat.
Proof.
  intro Hrem. unfold max_aligned_width.
  repeat match goal with
  | |- context [if ?c then _ else _] =>
    destruct c eqn:?; [|idtac]
  end; cbn [width_bytes].
  all: repeat match goal with
  | H : (_ && _)%bool = true |- _ =>
    apply andb_true_iff in H as [H _]; apply Nat.leb_le in H
  end; lia.
Qed.

Lemma split_chunks_partitions fuel pa n :
  (n <= fuel)%nat -> access_partition pa n (split_chunks_aux fuel pa n).
Proof.
  revert pa n. induction fuel as [|fuel IH]; intros pa [|n] Hn; try constructor; try lia.
  cbn [split_chunks_aux].
  set (w := max_aligned_width (bv_unsigned pa) (S n)).
  assert (Hw : (0 < width_bytes w <= S n)%nat) by (apply max_width_size; lia).
  replace (S n) with (width_bytes w + (S n - width_bytes w))%nat at 1 by lia.
  constructor. apply IH. lia.
Qed.

Corollary split_access_partitions pa w :
  access_partition pa (width_bytes w) (split_access_chunks pa w).
Proof. apply split_chunks_partitions. destruct w; cbn; lia. Qed.

Local Lemma advance_zero pa : advance pa 0 = pa.
Proof. apply bv_add_Z_0. Qed.

Local Lemma advance_succ pa n :
  advance pa (S n) = advance (bv_add_Z pa 1) n.
Proof.
  unfold advance. rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat n)) with (1 + Z.of_nat n)%Z by lia.
  apply bv_add_Z_add_l.
Qed.

Lemma mem_read_bytes_append ram pa n k :
  mem_read_bytes ram pa (n + k) =
  mem_read_bytes ram pa n ++ mem_read_bytes ram (advance pa n) k.
Proof.
  revert pa. induction n as [|n IH]; intro pa.
  - cbn [Nat.add mem_read_bytes app]. now rewrite advance_zero.
  - cbn [Nat.add mem_read_bytes app]. now rewrite IH, advance_succ.
Qed.

Local Lemma enqueue_aux_append pa xs ys :
  sbuf_enqueue_bytes_aux pa (xs ++ ys) =
  sbuf_enqueue_bytes_aux pa xs ++ sbuf_enqueue_bytes_aux (advance pa (length xs)) ys.
Proof.
  revert pa. induction xs as [|b xs IH]; intro pa.
  - cbn [length sbuf_enqueue_bytes_aux app]. now rewrite advance_zero.
  - cbn [length sbuf_enqueue_bytes_aux app]. now rewrite IH, advance_succ.
Qed.

Lemma enqueue_app sb pa xs ys :
  sbuf_enqueue_bytes sb pa (xs ++ ys) =
  sbuf_enqueue_bytes (sbuf_enqueue_bytes sb pa xs) (advance pa (length xs)) ys.
Proof. unfold sbuf_enqueue_bytes. rewrite enqueue_aux_append, app_assoc. reflexivity. Qed.

Definition ram_permission cfg cs priv access (chunk : paddr * AccessWidth) : Prop :=
  let '(pa, w) := chunk in
  pmp_check (csr_pmp cs) (effective_priv cs priv access) pa w access = true /\
  exists attrs,
    pma_check_access cfg pa w access false false = Some attrs /\
    pma_mem_type attrs = MainMemory.

(* One theorem for all widths and alignments, bounded only by the explicit
   partition and Bare/PMP/PMA hypotheses. No data bus writes occur yet. *)
Theorem store_ram_partition cfg cs priv tlb pa n chunks :
  access_partition pa n chunks ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  Forall (ram_permission cfg cs priv AccStore) chunks ->
  forall sb bs, length bs = n ->
    store_chunks cfg cs priv sb tlb chunks bs []
      (StoreOk (sbuf_enqueue_bytes sb pa bs) tlb).
Proof.
  intros Hpart. induction Hpart as [pa|pa w n chunks Hparts IH].
  - intros _ _ sb [|b bs] Hlen; [|discriminate Hlen].
    unfold sbuf_enqueue_bytes. cbn. rewrite app_nil_r. constructor.
  - intros Hbare Haccess sb bs Hlen.
    inversion Haccess as [|? ? Hperm Hrest]; subst.
    destruct Hperm as [Hpmp (attrs & Hpma & Hmain)].
    set (prefix := firstn (width_bytes w) bs).
    set (suffix := skipn (width_bytes w) bs).
    assert (Hp : length prefix = width_bytes w).
    { unfold prefix. rewrite length_firstn. lia. }
    assert (Hs : length suffix = n).
    { unfold suffix. rewrite length_skipn. lia. }
    assert (Hqueue : sbuf_enqueue_bytes sb pa bs =
      sbuf_enqueue_bytes (sbuf_enqueue_bytes sb pa prefix) (advance pa (width_bytes w)) suffix).
    { rewrite <- Hp, <- enqueue_app. unfold prefix, suffix. now rewrite firstn_skipn. }
    rewrite Hqueue.
    change (@nil BusTxn) with (@nil BusTxn ++ @nil BusTxn) at 1.
    eapply StoreChunks_Step with
      (sbuf1 := sbuf_enqueue_bytes sb pa prefix) (tlb1 := tlb).
    + apply StoreChunk_RamOk with (attrs := attrs).
      * now apply Trans_Bare.
      * exact Hpmp.
      * exact Hpma.
      * exact Hmain.
    + exact (IH Hbare Hrest _ _ Hs).
Qed.

Corollary store_ram_split cfg cs priv tlb pa w sb bs :
  translation_active cs (effective_priv cs priv AccStore) = false ->
  Forall (ram_permission cfg cs priv AccStore) (split_access_chunks pa w) ->
  length bs = width_bytes w ->
  store_chunks cfg cs priv sb tlb (split_access_chunks pa w) bs []
    (StoreOk (sbuf_enqueue_bytes sb pa bs) tlb).
Proof.
  intros Hbare Hperm Hlen.
  exact (store_ram_partition cfg cs priv tlb pa _ _
    (split_access_partitions pa w) Hbare Hperm sb bs Hlen).
Qed.

Lemma length_mem_read_bytes ram pa n : length (mem_read_bytes ram pa n) = n.
Proof. revert pa. induction n; intros pa; cbn; auto. Qed.

Lemma bytes_word_roundtrip w bytes :
  length bytes = width_bytes w ->
  word_to_le_bytes w (le_bytes_to_word64 bytes) = bytes.
Proof.
  intro Hlen. unfold word_to_le_bytes, le_bytes_to_word64.
  change (@length (bv 8) bytes = width_bytes w) in Hlen.
  assert (Hb : (0 <= little_endian_to_bv 8 bytes < bv_modulus 64)%Z).
  { pose proof (little_endian_to_bv_bound 8 bytes) as Hbound.
    rewrite Hlen in Hbound.
    assert ((2 ^ (Z.of_nat (width_bytes w) * Z.of_N 8) <= bv_modulus 64)%Z)
      by (destruct w; vm_compute; discriminate).
    lia. }
  rewrite (Z_to_bv_small 64 _ Hb).
  apply bv_to_little_endian_to_bv. unfold width_bytes_Z. now rewrite Hlen.
Qed.

Definition ram_read_txn ram (kind : ReadKind) (chunk : paddr * AccessWidth) : BusTxn :=
  let '(pa, w) := chunk in
  (BusLoad pa w kind, BusOk (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w)))).

Definition addressed_bytes pa bs : list (paddr * byte) :=
  map (fun e => (sb_addr e, sb_byte e)) (sbuf_enqueue_bytes_aux pa bs).

Definition read_bytes_of_kind (kind : ReadKind) (t : BusTxn) : list (paddr * byte) :=
  match t with
  | (BusLoad pa w k, BusOk d) =>
    if decide (k = kind) then addressed_bytes pa (word_to_le_bytes w d) else []
  | _ => []
  end.

Definition data_read_bytes := read_bytes_of_kind RData.

(* Projection of legal reads on one unchanged RAM. This says nothing
   about whether a particular partition passes PMP/PMA or bus-range checks. *)
Theorem partition_read_bytes_of_kind ram kind pa n chunks :
  access_partition pa n chunks ->
  flat_map (read_bytes_of_kind kind) (map (ram_read_txn ram kind) chunks) =
    addressed_bytes pa (mem_read_bytes ram pa n).
Proof.
  induction 1 as [pa|pa w n chunks Hparts IH].
  - reflexivity.
  - cbn [map flat_map ram_read_txn read_bytes_of_kind].
    destruct (decide (kind = kind)); [|contradiction].
    rewrite bytes_word_roundtrip by apply length_mem_read_bytes.
    rewrite IH, mem_read_bytes_append.
    unfold addressed_bytes. rewrite enqueue_aux_append, map_app.
    now rewrite length_mem_read_bytes.
Qed.

Theorem partition_read_bytes ram pa n chunks :
  access_partition pa n chunks ->
  flat_map data_read_bytes (map (ram_read_txn ram RData) chunks) =
    addressed_bytes pa (mem_read_bytes ram pa n).
Proof. apply partition_read_bytes_of_kind. Qed.

Local Lemma overlay_empty pa bs : sbuf_overlay_bytes [] pa bs = bs.
Proof. revert pa. induction bs; intro pa; cbn; congruence. Qed.

Lemma bus_txns_step_append {S} (bus : BusSlaveRel S) xs ys s0 s1 s2 :
  bus_txns_step bus xs s0 s1 -> bus_txns_step bus ys s1 s2 ->
  bus_txns_step bus (xs ++ ys) s0 s2.
Proof. induction 1; cbn; eauto using BusTxns_Cons. Qed.

Theorem load_ram_partition cfg cs priv tlb pa n chunks base size ram :
  access_partition pa n chunks ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  Forall (ram_permission cfg cs priv AccLoad) chunks ->
  Forall (fun '(addr, w) => range_contains base size addr w = true) chunks ->
  let txns := map (ram_read_txn ram RData) chunks in
  load_chunks cfg cs priv [] tlb chunks txns (LoadOk (mem_read_bytes ram pa n) tlb) /\
  bus_txns_step (ram_bus_step base size) txns ram ram.
Proof.
  intros Hparts Hbare. induction Hparts as [pa|pa w n chunks Hparts IH].
  - intros. split; constructor.
  - intros Haccess Hrange.
    inversion Haccess as [|? ? Hperm Hrest]; subst.
    inversion Hrange as [|? ? Hrange1 Hrange2]; subst.
    destruct Hperm as [Hpmp (attrs & Hpma & Hmain)].
    destruct (IH Hrest Hrange2) as [Hload Hbus].
    cbn [map]. split.
    + rewrite mem_read_bytes_append.
      change (ram_read_txn ram RData (pa, w) :: map (ram_read_txn ram RData) chunks)
        with ([ram_read_txn ram RData (pa, w)] ++ map (ram_read_txn ram RData) chunks).
      eapply LoadChunks_Step with
        (bs1 := mem_read_bytes ram pa (width_bytes w))
        (tlb1 := tlb) (res2 := LoadOk (mem_read_bytes ram (advance pa (width_bytes w)) n) tlb).
      * replace (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb)
          with (LoadOk (sbuf_overlay_bytes [] pa (word_to_le_bytes w
            (le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w))))) tlb)
          by (rewrite overlay_empty, bytes_word_roundtrip;
              [reflexivity | apply length_mem_read_bytes]).
        eapply LoadChunk_RamOk with (attrs := attrs) (txns := []).
        -- now apply Trans_Bare.
        -- exact Hpmp.
        -- exact Hpma.
        -- exact Hmain.
      * exact Hload.
    + cbn [ram_read_txn]. econstructor; [now apply Ram_Load | exact Hbus].
Qed.

Corollary load_ram_split cfg cs priv tlb pa w base size ram :
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  Forall (ram_permission cfg cs priv AccLoad) (split_access_chunks pa w) ->
  Forall (fun '(addr, width) => range_contains base size addr width = true)
    (split_access_chunks pa w) ->
  let txns := map (ram_read_txn ram RData) (split_access_chunks pa w) in
  load_chunks cfg cs priv [] tlb (split_access_chunks pa w) txns
    (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb) /\
  bus_txns_step (ram_bus_step base size) txns ram ram.
Proof. apply load_ram_partition, split_access_partitions. Qed.
