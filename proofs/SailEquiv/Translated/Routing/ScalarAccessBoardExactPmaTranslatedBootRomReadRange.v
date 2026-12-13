(** * Source and generated agreement for a translated boot ROM byte range *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessGeometry ScalarAccessReadRam ScalarAccessReadPmp Sv39EquivPmpScan
  ScalarAccessPmaRangeComposition ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessTranslatedRamRead ScalarAccessReadRangeSource BoardMmioTrace
  ScalarAccessBoardExactPmaBootRomReadRangeSource ScalarAccessBoardExactPmaBootRomReadProjection
  ScalarAccessBoardExactPmaBootRomReadGuard ScalarAccessBoardExactPmaCheckedBootRomReadRange.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_boot_rom_range_agrees translate cs priv tlb tlb'
    s s' sys (va : vaddr) (pa : paddr) len ai walk translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  (1 <= len <= 8)%nat ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run (handle)
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' =
    scalar_exact_board_pma_regions 0x80000000 ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = None ->
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  exists reads sail_reads,
    scalar_read_ranges translate cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadOk (mem_read_bytes rom pa len) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) reads sys sys /\
    board_mmio_trace board reads = [] /\
    sail_run (handle)
      (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data) ai
        false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload rom pa len))
      (s', mem) (translate_trace ++ sail_reads).
Proof.
  intros eff rom ram mem Hlen Hpriv Hsource Hsail Hregions Hpma Hpmp Hlegal
    Hallowed Hrange Hnowrap Hhtif.
  pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds. destruct Hbounds as [Hlo Hhi].
  change (0x1000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + Z.of_nat len <= 0x2000) in Hhi.
  destruct (scalar_ram_read_chunks_success (vb_rom_base board) (vb_rom_size board)
    cs eff rom pa len pma_rom_attrs Hallowed Hlo Hhi Hnowrap)
    as (reads & Hchunks_source & _ & Hbus_ram).
  pose proof (ScalarAccessBoardExactPmaBootRomReadRangeSource.scalar_read_chunks_success_is_reads
    _ _ _ Hchunks_source) as Hread_shapes.
  pose proof (ScalarAccessBoardExactPmaBootRomReadRangeSource.scalar_exact_board_rom_reads_route
    reads sys Hread_shapes Hbus_ram) as Hbus.
  assert (Hmmio : board_mmio_trace board reads = []).
  { apply (scalar_exact_board_rom_slave_reads_project_empty 0x80000000 reads rom rom).
    - eapply Forall_impl; [|exact Hread_shapes].
      intros [req resp] (addr & width & value & -> & ->). now exists addr, width, value.
    - exact Hbus_ram. }
  assert (Hsource_read : scalar_read_ranges translate cfg cs priv [] tlb [(va, len)]
      (walk ++ reads) (LoadOk (mem_read_bytes rom pa len) tlb')).
  { rewrite <- (app_nil_r reads).
    replace (LoadOk (mem_read_bytes rom pa len) tlb') with
      (LoadOk (mem_read_bytes rom pa len ++ []) tlb') by now rewrite app_nil_r.
    eapply ScalarReadRangesNext with (attrs := pma_rom_attrs) (result := LoadOk [] tlb').
    - exact Hsource.
    - exact Hpma.
    - now right.
    - exact Hchunks_source.
    - constructor. }
  assert (Hboard_size : 0 < 0x80000000 <= 0x80000000)
    by (split; [reflexivity|apply Z.le_refl]).
  assert (Hbytes : 0 < Z.of_nat len <= 8) by (clear - Hlen; lia).
  pose proof (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s' false pa
    (Z.of_nat len) Hboard_size Hregions Hbytes) as Hsail_pma.
  cbv beta iota zeta in Hsail_pma.
  change (pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs) in Hpma.
  rewrite Hpma in Hsail_pma.
  destruct Hsail_pma as [tpma Hpmarun].
  set (split := if Sail.is_aligned_paddr (ST.Physaddr pa) (Z.of_nat len)
    then ST.CannotSplit else ST.CanSplit).
  set (info := ST.Build_Phys_Mem_Access_Info split 0).
  assert (Hcheck : sail_run (handle)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false) (s', mem) (Values.Ok info) (s', mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (v := Values.Ok info) (s1 := (s', mem)) (tr1 := tpma) (tr2 := []).
    - apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. exact Hpmarun.
    - constructor. }
  assert (Hchecks : scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs =
    scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs).
  { unfold scalar_physical_checks. reflexivity. }
  rewrite Hchecks in Hallowed.
  destruct (sail_scalar_ram_pmp_from_source_checks board rom cs s' ram pa len pma_ram_attrs eff
    Hpmp Hlegal Hlen eq_refl Hallowed) as (more & chunk & Hchunks & Hpositive & Hsplit & Hguards).
  assert (Hsize : Z.of_nat (S more) * Z.of_nat chunk = Z.of_nat len).
  { rewrite <- Nat2Z.inj_mul. now rewrite <- Hchunks. }
  assert (Hsplit' : Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
    ST.returnM (Z.of_nat (S more), Z.of_nat chunk)).
  { unfold info, split. cbn [ST.Phys_Mem_Access_Info_granule_size_exp ST.Phys_Mem_Access_Info_splittable]. rewrite scalar_split_from_pma_info. exact Hsplit. }
  assert (Hguard' : forall i, 0 <= i < Z.of_nat (S more) ->
    let current := ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)) in
    exists tp tm,
      sail_run (handle)
        (Sail.pmpCheck current (Z.of_nat chunk) (ST.Load ST.Data) (pmp_sail_priv eff))
        (s', mem) None (s', mem) tp /\
      sail_run (handle)
        (Sail.within_mmio_readable current (Z.of_nat chunk)) (s', mem) false (s', mem) tm).
  { intros i Hi current.
    destruct (Hguards i Hi) as [tp Hguard].
    set (a := @add_vec_int 64 pa (i * Z.of_nat chunk)).
    assert (Hoffset : 0 <= i * Z.of_nat chunk < Z.of_nat len).
    { clear - Hi Hpositive Hsize.
      split; [apply Z.mul_nonneg_nonneg; lia |].
      rewrite <- Hsize. apply Z.mul_lt_mono_pos_r; lia. }
    assert (Ha : bv_unsigned a = bv_unsigned pa + i * Z.of_nat chunk).
    { unfold a. rewrite sail_scalar_address_offset, bv_add_Z_unsigned.
      apply bv_wrap_small.
      change (MachineWord.Z_idx 64) with 64%N.
      pose proof (bv_unsigned_in_range 64 pa) as Hpa.
      clear - Hpa Hoffset Hnowrap. lia. }
    change (@bv_unsigned 64%N a = bv_unsigned pa + i * Z.of_nat chunk) in Ha.
    assert (Hbelow : @bv_unsigned 64%N a < 0x2000).
    { rewrite Ha. clear - Hoffset Hhi. lia. }
    destruct (sail_exact_board_boot_rom_read_non_mmio s' mem a (Z.of_nat chunk) Hhtif
      Hbelow) as [tm Hmmio_chunk].
    exists tp, tm. exact (conj Hguard Hmmio_chunk). }
  rewrite <- Hpriv in Hsail, Hcheck, Hguard'.
  destruct (sail_exact_board_checked_boot_rom_read_range s' mem pa len more chunk
    (ST.AccessInfo_eff_privilege ai) ST.PBMT_PMA info (tpma ++ []) Hchunks Hpositive
    ltac:(clear - Hlen; lia) Hrange Hnowrap Hcheck Hsplit' Hguard') as [tread Hread].
  exists reads, (tread ++ []).
  refine (conj Hsource_read (conj Hbus (conj Hmmio _))).
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := translate_trace) (tr2 := tread ++ []); [exact Hsail|].
  cbn beta iota zeta.
  eapply sail_run_bind with (tr1 := tread) (tr2 := []);
    [apply sail_mem_read_from_checked_scalar; exact Hread|constructor].
Qed.
