(** * Exact RAM bytes of the generated checked scalar store *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamChunks SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessGeometry ScalarAccessWriteLoop ScalarAccessWriteBytes
  ScalarAccessWriteRam.

Open Scope Z_scope.

Local Lemma scalar_write_width_index n :
  Z.to_N (8 * Z.of_nat n) = (8 * N.of_nat n)%N.
Proof.
  apply N2Z.inj. rewrite Z2N.id by lia.
  rewrite N2Z.inj_mul, nat_N_Z. reflexivity.
Qed.

Local Lemma scalar_write_prefix_update ram pa len prefix chunk i
    (data : mword (8 * Z.of_nat len)) :
  (prefix + chunk <= len)%nat ->
  0 < Z.of_nat chunk ->
  Z.of_nat prefix = i * Z.of_nat chunk ->
  let payload := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) in
  let piece := scalar_write_chunk (chunk := Z.of_nat chunk) data i in
  mem_write_bytes (mem_write_bytes ram pa (firstn prefix payload)) (advance pa prefix)
    (bv_to_little_endian (Z.of_nat chunk) 8 (bv_unsigned piece)) =
  mem_write_bytes ram pa (firstn (prefix + chunk) payload).
Proof.
  intros Hfit Hpositive Hprefix payload piece.
  unfold piece, scalar_write_chunk.
  rewrite scalar_write_subrange_extract by exact Hpositive.
  replace (8 * i * Z.of_nat chunk) with (8 * Z.of_nat prefix) by (rewrite Hprefix; ring).
  unfold payload, MachineWord.Z_idx. clear payload piece.
  set (suffix := (len - prefix - chunk)%nat).
  assert (Hsum : len = (prefix + chunk + suffix)%nat) by (unfold suffix; lia).
  clearbody suffix. clear Hfit. subst len.
  change (bv (Z.to_N (8 * Z.of_nat (prefix + chunk + suffix)))) in data.
  rewrite (scalar_write_width_index prefix), (scalar_write_width_index chunk).
  remember (Z.to_N (8 * Z.of_nat (prefix + chunk + suffix))) as n eqn:Hn in data |- *.
  rewrite scalar_write_width_index in Hn. subst n.
  exact (scalar_store_commit_byte_slice ram pa prefix chunk suffix data).
Qed.

Theorem sail_checked_scalar_ram_write cfg s mem (pa : paddr) (len more chunk : nat)
    priv pbmt info tpma (data : mword (8 * Z.of_nat len)) :
  let count := Z.of_nat (S more) in
  let size := Z.of_nat chunk in
  let state := (s, mem) in
  (len = S more * chunk)%nat ->
  (1 <= chunk)%nat ->
  (len <= 8)%nat ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, size) ->
  (forall i ram, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * size)) in
    let current := (s, mkSailPhysicalMemory (sail_boot_rom mem) ram) in
    exists tp tm,
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck addr size (ST.Store ST.Data) priv) current None current tp /\
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.within_mmio_writable addr size) current false current tm) ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.checked_mem_write (ST.Physaddr pa) (Z.of_nat len) data (ST.Store ST.Data)
      pbmt priv tt false false false)
    state (Values.Ok true)
    (s, mkSailPhysicalMemory (sail_boot_rom mem)
      (mem_write_bytes (sail_main_ram mem) pa
        (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data)))) trace.
Proof.
  intros count size state Hlen Hpositive Hmax Hrange Hnowrap Hpma Hsplit Hguard.
  assert (Hwidth : count * size = Z.of_nat len).
  { unfold count, size. rewrite <- Nat2Z.inj_mul. now rewrite <- Hlen. }
  assert (Hchunk : (1 <= chunk <= 8)%nat).
  { unfold count, size in Hwidth. rewrite Nat2Z.inj_succ in Hwidth. nia. }
  set (payload := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data)).
  set (ram_at := fun i => mem_write_bytes (sail_main_ram mem) pa
    (firstn (Z.to_nat i * chunk) payload)).
  set (state_at := fun i => (s, mkSailPhysicalMemory (sail_boot_rom mem) (ram_at i))).
  assert (Hinitial : state_at 0 = state) by (unfold state_at, ram_at, state; destruct mem; reflexivity).
  assert (Hfinal : state_at count = (s, mkSailPhysicalMemory (sail_boot_rom mem)
    (mem_write_bytes (sail_main_ram mem) pa payload))).
  { unfold state_at, ram_at, count. rewrite Nat2Z.id, <- Hlen.
    assert (Hpayload : length payload = len).
    { unfold payload. rewrite length_bv_to_little_endian by lia. apply Nat2Z.id. }
    now rewrite <- Hpayload at 1; rewrite firstn_all. }
  assert (Hstep : forall i, 0 <= i < count ->
    let address := @add_vec_int 64 pa (i * size) in
    exists tp tm td,
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck (ST.Physaddr address) size (ST.Store ST.Data) priv)
        (state_at i) None (state_at i) tp /\
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.within_mmio_writable (ST.Physaddr address) size)
        (state_at i) false (state_at i) tm /\
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.write_ram ST.Write_plain (ST.Store ST.Data) (ST.Physaddr address) size
          (scalar_write_chunk data i) tt)
        (state_at i) true (state_at (i + 1)) td).
  { intros i Hi address.
    destruct (Hguard i (ram_at i) Hi) as (tp & tm & Hp & Hm).
    assert (Hlocal : sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) address chunk = true).
    { unfold address, sail_physical_byte_range in Hrange |- *.
      apply bool_decide_eq_true_1 in Hrange. apply bool_decide_true.
      rewrite sail_scalar_address_offset, bv_add_Z_unsigned, bv_wrap_small
        by (pose proof (bv_unsigned_in_range 64 pa); nia).
      fold size. nia. }
    set (prefix := (Z.to_nat i * chunk)%nat).
    assert (Hprefix : Z.of_nat prefix = i * size).
    { unfold prefix, size. rewrite Nat2Z.inj_mul, Z2Nat.id by lia. reflexivity. }
    assert (Hfit : (prefix + chunk <= len)%nat).
    { apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, Hprefix.
      fold size. rewrite <- Hwidth. nia. }
    assert (Hindex : (Z.to_nat (i + 1) * chunk = prefix + chunk)%nat).
    { unfold prefix. rewrite Z2Nat.inj_add by lia. cbn. lia. }
    assert (Haddr : address = advance pa prefix).
    { unfold address, advance. rewrite sail_scalar_address_offset, Hprefix. reflexivity. }
    pose proof (scalar_write_prefix_update (sail_main_ram mem) pa len prefix chunk i data
      Hfit ltac:(lia) Hprefix) as Hupdate.
    cbv zeta in Hupdate. fold size payload in Hupdate. rewrite <- Haddr in Hupdate.
    destruct (sail_write_scalar_ram_bytes cfg s
      (mkSailPhysicalMemory (sail_boot_rom mem) (ram_at i)) address chunk
      (scalar_write_chunk data i) Hchunk Hlocal) as [td Hwrite].
    exists tp, tm, td. split; [exact Hp | split; [exact Hm |]].
    unfold state_at, ram_at in *.
    fold payload in Hwrite. fold prefix in Hwrite.
    rewrite Hindex. rewrite <- Hupdate. exact Hwrite. }
  destruct (sail_checked_scalar_ram_write_from_chunks (sail_scalar_physical_effects cfg)
    ltac:(intros; destruct st; reflexivity) (Z.of_nat len) more size priv pbmt pa state
    info tpma state_at data Hinitial Hpma Hsplit Hstep) as [trace Hrun].
  cbv zeta in Hrun. fold count in Hrun. rewrite Hfinal in Hrun. now exists trace.
Qed.
