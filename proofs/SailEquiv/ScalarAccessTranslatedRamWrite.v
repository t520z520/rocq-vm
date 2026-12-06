(** * Paired translated scalar RAM stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessWriteRam ScalarAccessWriteRangeSource
  ScalarAccessWriteAnnounce ScalarAccessCheckedRamWrite ScalarAccessTranslateWrite
  ScalarAccessReadPmp ScalarAccessSailPma ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessTranslatedRamRead MemComposition HartStateEquiv PmpEquiv
  Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_translated_ram_store_range_agrees bcfg cfg translate cs priv tlb tlb'
    s s' rom ram (va : vaddr) (pa : paddr) len (value : mword (8 * Z.of_nat len))
    ai attrs walk translate_trace :
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  (1 <= len <= 8)%nat ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  scalar_data_pma_allows s' true pa (Z.of_nat len) ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  exists sail_writes,
    scalar_write_ranges translate cfg cs priv [] tlb [(va, len)] bytes walk (StoreOk buffer tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (scalar_drain_txns buffer) ram final_ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) value
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true)
      (s', mkSailPhysicalMemory rom final_ram) (translate_trace ++ sail_writes).
Proof.
  intros eff mem Hlen Hpriv Hsource Hsail Hsail_pma Hpma Hram Hpmp Hlegal
    Hallowed Hrange Hnowrap Hhtif Hclint Hsig bytes buffer final_ram.
  pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds. destruct Hbounds as [Hlo Hhi].
  destruct (scalar_ram_write_range_success (vb_ram_base bcfg) (vb_ram_size bcfg)
    translate cfg cs priv tlb ram va pa len tlb' attrs bytes walk Hsource Hpma Hram
    Hallowed Hlo Hhi Hnowrap) as [Hstore Hbus].
  assert (Hbytes : @length byte bytes = len).
  { change (@length (bv 8) bytes = len). unfold bytes.
    rewrite length_bv_to_little_endian by lia. apply Nat2Z.id. }
  assert (Hprefix : @firstn byte len bytes = bytes).
  { rewrite <- Hbytes at 1. apply firstn_all. }
  rewrite Hprefix in Hstore, Hbus.
  destruct Hsail_pma as [tpma Hpmarun].
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hcheck : sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false) (s', mem) (Values.Ok info) (s', mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := (s', mem)) (tr1 := tpma) (tr2 := []).
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hpmarun.
    - constructor. }
  destruct (sail_scalar_ram_store_pmp_from_source_checks bcfg rom cs s' ram pa len attrs eff
    Hpmp Hlegal Hlen Hram Hallowed) as (more & chunk & Hchunks & Hpositive & Hsplit & _).
  assert (Hsize : Z.of_nat (S more) * Z.of_nat chunk = Z.of_nat len).
  { rewrite <- Nat2Z.inj_mul. now rewrite <- Hchunks. }
  assert (Hchunk8 : (1 <= chunk <= 8)%nat).
  { rewrite Nat2Z.inj_succ in Hsize. nia. }
  assert (Hsplit' : Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (Z.of_nat (S more), Z.of_nat chunk)).
  { unfold info, split. cbn [ST.Phys_Mem_Access_Info_granule_size_exp ST.Phys_Mem_Access_Info_splittable].
    rewrite ScalarAccessTranslatedRamRead.scalar_split_from_pma_info. exact Hsplit. }
  assert (Hguards : forall i current_ram, 0 <= i < Z.of_nat (S more) ->
    let current := ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)) in
    let state := (s', mkSailPhysicalMemory rom current_ram) in
    exists tp tm,
      sail_run (sail_scalar_physical_effects bcfg)
        (Sail.pmpCheck current (Z.of_nat chunk) (ST.Store ST.Data) (pmp_sail_priv eff))
        state None state tp /\
      sail_run (sail_scalar_physical_effects bcfg)
        (Sail.within_mmio_writable current (Z.of_nat chunk)) state false state tm).
  { intros i current_ram Hi current state.
    destruct (sail_scalar_ram_store_pmp_from_source_checks bcfg rom cs s' current_ram
      pa len attrs eff Hpmp Hlegal Hlen Hram Hallowed)
      as (other_more & other_chunk & _ & _ & Hsplit_other & Hguard_other).
    rewrite Hsplit in Hsplit_other.
    pose proof (f_equal (fun (m : ST.M (Z * Z)) =>
      match m with SI.Ret answer => answer | SI.Next _ _ => (0, 0) end) Hsplit_other) as Hpair.
    change ((Z.of_nat (S more), Z.of_nat chunk) =
      (Z.of_nat (S other_more), Z.of_nat other_chunk)) in Hpair.
    assert (other_more = more)
      by (apply Nat.succ_inj, Nat2Z.inj; symmetry; exact (f_equal fst Hpair)).
    assert (other_chunk = chunk)
      by (apply Nat2Z.inj; symmetry; exact (f_equal snd Hpair)).
    subst other_more other_chunk.
    destruct (Hguard_other i Hi) as [tp Hguard].
    set (a := @add_vec_int 64 pa (i * Z.of_nat chunk)).
    assert (Hoffset : 0 <= i * Z.of_nat chunk < Z.of_nat len).
    { split; [apply Z.mul_nonneg_nonneg; lia |].
      rewrite <- Hsize. apply Z.mul_lt_mono_pos_r; lia. }
    assert (Ha : bv_unsigned a = bv_unsigned pa + i * Z.of_nat chunk).
    { unfold a. rewrite sail_scalar_address_offset, bv_add_Z_unsigned.
      apply bv_wrap_small.
      change (MachineWord.Z_idx 64) with 64%N.
      pose proof (bv_unsigned_in_range 64 pa). lia. }
    change (@bv_unsigned 64%N a = bv_unsigned pa + i * Z.of_nat chunk) in Ha.
    destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base bcfg) (vb_ram_size bcfg)
      s' current_ram a (Z.of_nat chunk) ltac:(lia) Hhtif ltac:(rewrite Ha; nia)
      ltac:(rewrite Ha; nia)) as [tm Hmmio].
    exists tp, tm. split; [exact Hguard |].
    eapply ram_read_run_embeds_into_scalar_board with
      (sr := (s', current_ram)) (sr' := (s', current_ram)).
    exact Hmmio. }
  destruct (sail_scalar_ram_announce_from_chunks (sail_scalar_physical_effects bcfg)
    ltac:(intros; destruct st; reflexivity) (Z.of_nat len) more (Z.of_nat chunk)
    (pmp_sail_priv eff) ST.PBMT_PMA pa (s', mem) info (tpma ++ []) Hcheck Hsplit')
    as [ta Hannounce].
  { intros i Hi current.
    destruct (Hguards i ram Hi) as (tp & tm & Hp & Hm).
    pose proof (sail_announce_scalar_ram_write bcfg s' mem
      (@add_vec_int 64 pa (i * Z.of_nat chunk)) chunk Hchunk8) as Ha.
    exists tp, tm, [SI.IEvent (SI.MemAddressAnnounce
      (scalar_ram_write_request (@add_vec_int 64 pa (i * Z.of_nat chunk)) chunk)) tt].
    exact (conj Hp (conj Hm Ha)). }
  destruct (sail_checked_scalar_ram_write bcfg s' mem pa len more chunk
    (pmp_sail_priv eff) ST.PBMT_PMA info (tpma ++ []) value Hchunks Hpositive ltac:(lia)
    Hrange Hnowrap Hcheck Hsplit' Hguards) as [tw Hwrite].
  rewrite <- Hpriv in Hsail, Hannounce, Hwrite.
  exists (ta ++ tw). split; [exact Hstore | split; [exact Hbus |]].
  eapply sail_translate_and_write_scalar_ram;
    [exact Hsail | exact Hannounce | exact Hwrite].
Qed.
