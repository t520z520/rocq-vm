(** * A checked scalar read from byte-packed physical callbacks *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamChunks SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessGeometry ScalarAccessReadLoop ScalarAccessReadPacking
  ScalarAccessReadBytes ScalarAccessReadRam.

Open Scope Z_scope.

Local Lemma scalar_nat_width_index n :
  Z.to_N (8 * Z.of_nat n) = (8 * N.of_nat n)%N.
Proof.
  apply N2Z.inj. rewrite Z2N.id by lia.
  rewrite N2Z.inj_mul, nat_N_Z. reflexivity.
Qed.

Theorem sail_checked_scalar_physical_read_range cfg s mem image base extent
    (pa : paddr) (len more chunk : nat) priv pbmt info tpma :
  let count := Z.of_nat (S more) in
  let size := Z.of_nat chunk in
  let state := (s, mem) in
  (len = S more * chunk)%nat ->
  (1 <= chunk)%nat ->
  (len <= 8)%nat ->
  sail_physical_byte_range base extent pa len = true ->
  (forall addr n, (1 <= n <= 8)%nat ->
    sail_physical_byte_range base extent addr n = true ->
    exists trace, sail_run (sail_scalar_physical_effects cfg)
      (Sail.read_ram ST.Read_plain (ST.Load ST.Data) (ST.Physaddr addr) (Z.of_nat n) false)
      state (scalar_ram_read_payload image addr n, tt) state trace) ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, size) ->
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * size)) in
    exists tp tm,
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck addr size (ST.Load ST.Data) priv) state None state tp /\
      sail_run (sail_scalar_physical_effects cfg)
        (Sail.within_mmio_readable addr size) state false state tm) ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) (Z.of_nat len)
      false false false false)
    state (Values.Ok (scalar_ram_read_payload image pa len, tt))
    state trace.
Proof.
  intros count size state Hlen Hpositive Hmax Hrange Hread_image Hnowrap Hpma Hsplit Hguard.
  assert (Hwidth : count * size = Z.of_nat len).
  { unfold count, size. rewrite <- Nat2Z.inj_mul. now rewrite <- Hlen. }
  set (word := Z_to_bv (Z.to_N (8 * count * size))
    (little_endian_to_bv 8 (mem_read_bytes image pa len))).
  assert (Hpiece : forall i, 0 <= i < count ->
      let current := @add_vec_int 64 pa (i * size) in
      scalar_read_piece count size word i = scalar_ram_read_payload image current chunk).
  { intros i Hi current.
    set (prefix := (Z.to_nat i * chunk)%nat).
    set (suffix := (len - prefix - chunk)%nat).
    assert (Hprefix : Z.of_nat prefix = i * size).
    { unfold prefix, size. rewrite Nat2Z.inj_mul, Z2Nat.id by lia. reflexivity. }
    assert (Hsum : (prefix + chunk + suffix = len)%nat).
    { assert (Hfit : (prefix + chunk <= len)%nat).
      { apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, Hprefix.
        fold size. rewrite <- Hwidth. nia. }
      unfold suffix. lia. }
    assert (Hcurrent : current = advance pa prefix).
    { unfold current, advance. rewrite sail_scalar_address_offset, Hprefix. reflexivity. }
    rewrite Hcurrent. unfold scalar_read_piece, word, scalar_ram_read_payload.
    replace (8 * count * size) with (8 * Z.of_nat len) by nia.
    replace (8 * i * size) with (8 * Z.of_nat prefix) by (rewrite Hprefix; ring).
    unfold size, MachineWord.Z_idx. rewrite !scalar_nat_width_index.
    pose proof (scalar_ram_read_extract_subrange image pa prefix chunk suffix) as Hslice.
    rewrite Hsum in Hslice.
    apply bv_eq. apply (f_equal bv_unsigned) in Hslice.
    rewrite !bv_extract_unsigned in Hslice |- *.
    rewrite !Z_to_bv_unsigned in Hslice |- *.
    rewrite (scalar_nat_width_index chunk). exact Hslice. }
  assert (Hchunk : (1 <= chunk <= 8)%nat).
  { unfold count, size in Hwidth. rewrite Nat2Z.inj_succ in Hwidth. nia. }
  destruct (sail_checked_scalar_ram_read_from_chunks (sail_scalar_physical_effects cfg)
    ltac:(intros; destruct st; reflexivity) (Z.of_nat len) more size priv pbmt pa state
    info tpma (scalar_read_piece count size word) Hpma Hsplit) as [trace Hrun].
  { intros i Hi addr.
    destruct (Hguard i Hi) as (tp & tm & Hp & Hm).
    assert (Hlocal : sail_physical_byte_range base extent
      (@add_vec_int 64 pa (i * size)) chunk = true).
    { unfold sail_physical_byte_range in Hrange |- *.
      apply bool_decide_eq_true_1 in Hrange. apply bool_decide_true.
      rewrite sail_scalar_address_offset, bv_add_Z_unsigned, bv_wrap_small
        by (pose proof (bv_unsigned_in_range 64 pa); nia).
      fold size. nia. }
    destruct (Hread_image
      (@add_vec_int 64 pa (i * size)) chunk Hchunk Hlocal) as [td Hread].
    exists tp, tm, td. split; [exact Hp | split; [exact Hm |]].
    rewrite Hpiece by exact Hi. exact Hread. }
  exists trace.
  rewrite scalar_read_accumulate_zeros in Hrun by (fold count; nia).
  assert (Hcast : (autocast word : mword (8 * Z.of_nat len)) =
      scalar_ram_read_payload image pa len).
  { unfold word, scalar_ram_read_payload.
    replace (8 * count * size) with (8 * Z.of_nat len) by nia.
    apply autocast_refl. }
  lazymatch type of Hrun with
  | sail_run ?h ?m ?st _ ?st' ?tr =>
      change (sail_run h m st
        (Values.Ok ((autocast word : mword (8 * Z.of_nat len)), tt)) st' tr) in Hrun
  end.
  now rewrite Hcast in Hrun.
Qed.
