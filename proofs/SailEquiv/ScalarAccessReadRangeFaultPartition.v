(** * Automatic contiguous prefix partition for scalar-read PMP faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceGeometry
  ScalarAccessGeometry ScalarAccessWritePmpFault ScalarAccessReadRangeFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition read_access_of_check (check : paddr * AccessWidth * bool)
    : paddr * AccessWidth := (fst (fst check), snd (fst check)).

Local Lemma scalar_advance_blocks (pa : paddr) (i n : nat) :
  advance pa (S i * n) = advance (advance pa (i * n)) n.
Proof.
  unfold advance. rewrite <- bv_add_Z_add_l.
  f_equal. change (Z.of_nat (n + i * n) = Z.of_nat (i * n) + Z.of_nat n).
  rewrite Nat2Z.inj_add. lia.
Qed.

Local Lemma scalar_uniform_partition_prefix (pa : paddr) (w : AccessWidth)
    (start count : nat) :
  access_partition (advance pa (start * width_bytes w))
    (count * width_bytes w)
    (map (fun i => (advance pa (i * width_bytes w), w)) (seq start count)).
Proof.
  cbv zeta.
  revert start. induction count as [|count IH]; intro start.
  - constructor.
  - cbn [Nat.mul seq map]. constructor.
    rewrite <- scalar_advance_blocks. apply IH.
Qed.

Local Lemma firstn_prefix {A} (prefix rest : list A) :
  firstn (length prefix) (prefix ++ rest) = prefix.
Proof.
  induction prefix as [|a prefix IH]; cbn; [reflexivity|].
  now f_equal.
Qed.

Local Lemma firstn_map_seq_from {A} (f : nat -> A) start n k :
  (k <= n)%nat ->
  firstn k (map f (seq start n)) = map f (seq start k).
Proof.
  revert start n. induction k as [|k IH]; intros start n Hle.
  - reflexivity.
  - destruct n as [|n]; [lia|].
    cbn [firstn seq map]. f_equal. apply IH. lia.
Qed.

(** A MainMemory first-denial check list has a contiguous, uniform-width
    successful prefix. This supplies the partition and prefix length needed
    by [scalar_ram_read_first_pmp_denied_source]. *)
Theorem scalar_read_first_denied_prefix_has_partition cs eff pa len attrs fault :
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault ->
  exists prefix width suffix prefix_len,
    scalar_physical_checks cs eff AccLoad pa len attrs =
      prefix ++ (fault, width, false) :: suffix /\
    Forall (fun '(_, _, allowed) => allowed = true) prefix /\
    access_partition pa prefix_len (map read_access_of_check prefix) /\
    (prefix_len <= len)%nat.
Proof.
  intros Hlen Hmain Hdenied.
  destruct (scalar_first_denied_prefix _ _ Hdenied)
    as (prefix & width & suffix & Hshape & Hall).
  set (w := scalar_uniform_width pa len).
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - pose proof (sail_scalar_nonstandard_ram_plan cs eff AccLoad pa len attrs
      Hlen Hodd Hmain) as (_ & _ & Hplan).
    assert (Hfalse : pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa)
      (Z.of_nat len) AccLoad all_pmp_indices = false).
    { assert (HdenIn : In (fault, width, false)
        (scalar_physical_checks cs eff AccLoad pa len attrs)).
      { rewrite Hshape. apply in_or_app. right. now left. }
      rewrite Hplan in HdenIn. apply in_map_iff in HdenIn as [i [Heq _]].
      pose proof (f_equal snd Heq) as Hdec. inversion Hdec. reflexivity. }
    assert (Hempty : prefix = []).
    { destruct prefix as [|entry prefix]; [reflexivity|].
      destruct entry as [[entry_pa entry_w] entry_ok].
      assert (Hin : In ((entry_pa, entry_w), entry_ok)
        (scalar_physical_checks cs eff AccLoad pa len attrs)).
      { rewrite Hshape. apply in_or_app. left. now left. }
      pose proof (proj1 (Forall_forall _ _) Hall
        ((entry_pa, entry_w), entry_ok) (or_introl eq_refl)) as Hallowed.
      rewrite Hplan in Hin. apply in_map_iff in Hin as [i [Heq _]].
      pose proof (f_equal snd Heq) as Hentry.
      cbn in Hallowed. rewrite Hfalse in Hentry. rewrite Hallowed in Hentry.
      discriminate. }
    subst prefix. exists [], width, suffix, 0%nat.
    split; [exact Hshape|]. split; [exact Hall|].
    split; [constructor|lia].
  - pose proof (sail_scalar_native_plan_agrees cs eff AccLoad pa len attrs
      Hlen Hodd) as (sail_count & Hsplit & Hplan).
    assert (Hlength : (length prefix < Z.to_nat sail_count)%nat).
    { assert (Hbound : (length prefix < length
        (scalar_physical_checks cs eff AccLoad pa len attrs))%nat).
      { rewrite Hshape, app_length. cbn. lia. }
      rewrite Hplan, length_map, length_seq in Hbound. exact Hbound. }
    assert (Hprefix_plan : prefix = firstn (length prefix)
      (map (fun i =>
        let addr := @add_vec_int 64 pa (Z.of_nat i * width_bytes_Z w) in
        (addr, w, pmp_check (csr_pmp cs) eff addr w AccLoad))
        (seq 0 (Z.to_nat sail_count)))).
    { transitivity (firstn (length prefix)
        (scalar_physical_checks cs eff AccLoad pa len attrs)).
      - rewrite Hshape. symmetry. apply firstn_prefix.
      - now rewrite Hplan. }
    assert (Hchunks : map read_access_of_check prefix =
      map (fun i => (advance pa (i * width_bytes w), w))
        (seq 0 (length prefix))).
    { rewrite Hprefix_plan at 1. rewrite firstn_map_seq_from by lia.
      rewrite map_map. apply map_ext. intro i.
      unfold read_access_of_check, width_bytes_Z, advance. cbn.
      rewrite sail_scalar_address_offset, Nat2Z.inj_mul. reflexivity. }
    exists prefix, width, suffix, (length prefix * width_bytes w)%nat.
    split; [exact Hshape|]. split; [exact Hall|].
    pose proof (scalar_uniform_partition_prefix pa w 0 (length prefix)) as Hpart.
    cbn [Nat.mul] in Hpart. unfold advance in Hpart.
    rewrite bv_add_Z_0 in Hpart. split.
    + now rewrite Hchunks.
    + pose proof (scalar_uniform_width_covers pa len) as Hcover.
      assert (Hpos : (0 < width_bytes w)%nat) by (destruct w; cbn; lia).
      assert (Hcount : (Z.to_nat sail_count = len / width_bytes w)%nat).
      { pose proof (sail_scalar_native_width_agrees pa len Hlen Hodd) as Hnative.
        rewrite Hsplit in Hnative. inversion Hnative. unfold w.
        rewrite Nat2Z.id. reflexivity. }
      unfold w in Hcover. rewrite <- Hcover.
      assert (Hprefix_le : (length prefix <= len / width_bytes w)%nat).
      { rewrite Hcount in Hlength. lia. }
      apply Nat.mul_le_mono; [exact Hprefix_le|apply Nat.le_refl].
Qed.

(** Feed the automatically extracted allowed prefix into the real source
    range relation. Bounds for the whole scalar access suffice for the prefix. *)
Theorem scalar_ram_read_range_first_pmp_denied_source_auto
    translate cfg cs priv tlb tlb' sbuf va pa len rest ts1 attrs fault
    base size ram :
  translate cfg cs tlb priv AccLoad va ts1 (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad)
      AccLoad pa len attrs) = Some fault ->
  base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= base + size ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists reads prefix_len,
    scalar_read_ranges translate cfg cs priv sbuf tlb ((va, len) :: rest)
      (ts1 ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    scalar_read_chunks sbuf
      (scalar_physical_checks cs (effective_priv cs priv AccLoad)
        AccLoad pa len attrs) reads (inr fault) /\
    bus_txns_step (ram_bus_step base size) reads ram ram /\
    flat_map data_read_bytes reads =
      addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= len)%nat.
Proof.
  intros Htrans Hpma Hlen Hmain Hdenied Hlo Hhi Hwrap.
  destruct (scalar_read_first_denied_prefix_has_partition cs
    (effective_priv cs priv AccLoad) pa len attrs fault) as
    (prefix & width & suffix & prefix_len & [Hshape [Hall [Hpart Hlenprefix]]]);
    [exact Hlen|exact Hmain|exact Hdenied|].
  exists (map (fun check => ram_read_txn ram RData
      (read_access_of_check check)) prefix), prefix_len.
  set (reads := map (fun check => ram_read_txn ram RData
      (read_access_of_check check)) prefix).
  assert (Hchunks : scalar_read_chunks sbuf
      (scalar_physical_checks cs (effective_priv cs priv AccLoad)
        AccLoad pa len attrs) reads (inr fault)).
  { unfold reads. rewrite Hshape. now apply scalar_read_chunks_denied_after_prefix. }
  split.
  - eapply ScalarReadRangesAccessFault with (attrs := attrs) (fault := fault)
      (ts1 := ts1) (ts2 := reads).
    + exact Htrans.
    + exact Hpma.
    + now left.
    + exact Hchunks.
  - split; [exact Hchunks|].
    pose proof (scalar_read_prefix_ram_effect base size ram pa prefix_len
      (map read_access_of_check prefix) Hpart Hlo ltac:(lia) ltac:(lia))
      as [Hbus Hbytes].
    unfold reads. split; [|split; [|exact Hlenprefix]].
    + replace (map (fun check => ram_read_txn ram RData
          (read_access_of_check check)) prefix)
        with (map (ram_read_txn ram RData) (map read_access_of_check prefix))
        by (rewrite map_map; reflexivity).
      exact Hbus.
    + replace (map (fun check => ram_read_txn ram RData
          (read_access_of_check check)) prefix)
        with (map (ram_read_txn ram RData) (map read_access_of_check prefix))
        by (rewrite map_map; reflexivity).
      exact Hbytes.
Qed.
