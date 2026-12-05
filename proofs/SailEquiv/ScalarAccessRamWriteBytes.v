(** * Nonstandard Sail scalar RAM writes and source byte drains *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailRun StoreBuffer RamDrain
  RamWriteAdapter SailPhysicalBus SailScalarPhysicalBus ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_first_denied_all_allowed {I : Type}
    (address : I -> paddr) (width : AccessWidth) (indices : list I) :
  scalar_first_denied
    (map (fun i => (address i, width, true)) indices) = None.
Proof. induction indices; cbn; assumption || reflexivity. Qed.

(** The source buffers the payload of one physical RAM fragment. Its byte
    drains produce the same map as the raw Sail write to that fragment. *)
Theorem sail_scalar_ram_write_same_memory cfg s mem req value tags
    (cs : CsrState) (eff : PrivilegeMode) (len : nat) (attrs : PMAAttributes) :
  sail_nonstandard_scalar_write_bytes req = Some len ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  let pa := ram_address req in
  scalar_aligned_odd_range pa len = true ->
  pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len) AccStore all_pmp_indices = true ->
  sail_physical_byte_range (vb_ram_base cfg) (vb_ram_size cfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  let chunks := scalar_physical_checks cs eff AccStore pa len attrs in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes (sail_main_ram mem) pa bytes in
  scalar_first_denied chunks = None /\
  scalar_write_range attrs chunks [] pa len bytes [] (None, buffer) /\
  bus_txns_step (ram_bus_step (vb_ram_base cfg) (vb_ram_size cfg))
    (scalar_drain_txns buffer) (sail_main_ram mem) final_ram /\
  sail_scalar_physical_effects cfg _ (SI.MemWrite req value tags) (s, mem) =
    Some (inl None, (s, mkSailPhysicalMemory (sail_boot_rom mem) final_ram)).
Proof.
  intros Hreq Hlen Hmain pa Hodd Hpmp Hrange Hwrap chunks bytes buffer final_ram.
  assert (Hbytes : length bytes = len).
  { unfold bytes. rewrite length_bv_to_little_endian by lia. apply Nat2Z.id. }
  split.
  - unfold chunks.
    destruct (sail_scalar_nonstandard_ram_plan cs eff AccStore pa len attrs Hlen Hodd Hmain)
      as [_ [_ Hplan]].
    rewrite Hplan, Hpmp. apply scalar_first_denied_all_allowed.
  - split.
    + assert (Hprefix : firstn len bytes = bytes).
      { rewrite <- Hbytes at 1. apply firstn_all. }
      unfold scalar_write_range. rewrite Hmain.
      split; [reflexivity|].
      change ((@None paddr, buffer) = (None, sbuf_enqueue_bytes [] pa (firstn len bytes))).
      now rewrite Hprefix.
    + split.
      * unfold scalar_drain_txns, buffer, final_ram.
        change (bus_txns_step (ram_bus_step (vb_ram_base cfg) (vb_ram_size cfg))
          (map drain_txn (sbuf_enqueue_bytes_aux pa bytes)) (sail_main_ram mem)
          (mem_write_bytes (sail_main_ram mem) pa bytes)).
        rewrite <- commit_enqueued_bytes.
        pose proof Hrange as Hbounds.
        unfold sail_physical_byte_range in Hbounds.
        apply bool_decide_eq_true_1 in Hbounds.
        change (@length byte bytes = len) in Hbytes.
        apply commit_drains_in_ram, RamDrain.enqueued_bytes_in_range.
        -- exact (proj1 Hbounds).
        -- rewrite Hbytes. exact (proj2 Hbounds).
        -- now rewrite Hbytes.
      * apply sail_nonstandard_scalar_store_ram; assumption.
Qed.
