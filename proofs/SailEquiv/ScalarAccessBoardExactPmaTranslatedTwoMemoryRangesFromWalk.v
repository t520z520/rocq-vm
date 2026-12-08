(** * A load split across translated RAM or boot ROM ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessReadRam
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  SailBridge SailRun PmpEquiv FenceEquiv SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTwoSuccessfulWalks
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessVirtualRead ScalarAccessTrapHandler ClockBridge PCBridge RamChunks
  ScalarAccessVirtualReadRangeComposition
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_two_memory_ranges_from_walks
    from_rom_low from_rom_high h sys s va pa_low pa_high w len second walk_low walk_high tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let bus := bus_route_step board (MasterHart 0) in
  let high_va := fst second in
  let len_high := snd second in
  let width := width_bytes_Z w in
  let image_low := scalar_exact_board_read_image from_rom_low sys in
  let image_high := scalar_exact_board_read_image from_rom_high sys in
  let bytes_low := mem_read_bytes image_low pa_low len in
  let bytes_high := mem_read_bytes image_high pa_high len_high in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad high_va walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_memory_read_range from_rom_high cs eff pa_high len_high ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists mid high ttrans_low ttrans_high trace reads_low reads_high,
    let data_trace := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr high_va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (high, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Ok (Z_to_bv (Z.to_N (8 * width)) (little_endian_to_bv 8 (bytes_low ++ bytes_high))))
      (high, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace
      (LoadOk (bytes_low ++ bytes_high) tlb') /\
    bus_txns_step bus data_trace sys sys /\
    board_mmio_trace board data_trace = [] /\
    R_hart (set_tlb h tlb') high /\
    R_scalar_direct_translation_cache tlb' high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff rom ram mem ai bus high_va len_high width image_low image_high bytes_low bytes_high
    Hmis Hactive Hplan Hsrc_low Hallow_low
    Hsrc_high Hallow_high Hsingle Hram_low Hram_high Hroute_walk_low Hroute_walk_high
    Hhart Hcache Hpaging Hsatp Hregions Hhtif Huser Hsse Hpbmt Hlegal.
  destruct (scalar_exact_board_translated_read_range_sizes va w len second Hplan)
    as [Hlen_low Hlen_high].
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_exact_board_two_successful_walks h s rom ram ram AccLoad
    va high_va pa_low pa_high walk_low walk_high tlb_mid tlb' Sv39PermLoad
    Hsrc_low Hsrc_high Hram_low Hram_high Hhart Hcache Hpaging Hsatp
    Hregions Hhtif Huser Hsse Hpbmt Hlegal) as
    (mid & high & ttrans_low & ttrans_high & Htranslate_low & Htranslate_high &
      Htrace_low & Htrace_high & Hmid & Hhigh & Hcache_mid & Hcache_high & Hframe_mid & Hframe).
  assert (Hregions_mid : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000).
  { now rewrite Hframe_mid by discriminate. }
  assert (Hhtif_mid : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None).
  { now rewrite Hframe_mid by discriminate. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hregions_high : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) high =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hregions. }
  assert (Hhtif_high : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) high = None).
  { now rewrite Hframe by discriminate. }
  destruct (scalar_exact_board_translated_memory_read_range from_rom_low cs priv tlb tlb_mid
    s mid sys va pa_low len ai walk_low ttrans_low Hlen_low eq_refl Hsrc_low Htranslate_low
    Hregions_mid Hhtif_mid (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hsingle Hram_low Hroute_walk_low)
    as (reads_low & tread_low & Hsource_low & Hroute_low & Hprojection_low & Hlow_run).
  destruct (scalar_exact_board_translated_memory_read_range from_rom_high cs priv tlb_mid tlb'
    mid high sys high_va pa_high len_high ai walk_high ttrans_high Hlen_high eq_refl Hsrc_high Htranslate_high
    Hregions_high Hhtif_high (R_hart_pmp _ _ Hhigh) Hlegal Hallow_high Hsingle Hram_high Hroute_walk_high)
    as (reads_high & tread_high & Hsource_high & Hroute_high & Hprojection_high & Hhigh_run).
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & Hsplit & Hsecond).
  assert (Hlen_low_Z : Z.to_nat (Z.of_nat len) = len) by apply Nat2Z.id.
  assert (Hlen_high_Z : Z.of_nat len_high = width - Z.of_nat len).
  { unfold len_high, width. rewrite Hsecond. cbn [snd]. unfold width_bytes_Z in *.
    rewrite Nat2Z.inj_sub; [reflexivity|clear - Hfirst; lia]. }
  assert (Hlen_high_N : Z.to_nat (width - Z.of_nat len) = len_high)
    by (rewrite <- Hlen_high_Z; apply Nat2Z.id).
  assert (Hsecond_addr : high_va = @add_vec_int 64 va (Z.of_nat len)).
  { unfold high_va. rewrite Hsecond. reflexivity. }
  assert (Hsource_low_N : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, Z.to_nat (Z.of_nat len))] (walk_low ++ reads_low) (LoadOk bytes_low tlb_mid)).
  { now rewrite Hlen_low_Z. }
  assert (Hsource_high_N : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb_mid
    [(@add_vec_int 64 va (Z.of_nat len), Z.to_nat (width - Z.of_nat len))]
    (walk_high ++ reads_high) (LoadOk bytes_high tlb')).
  { now rewrite Hlen_high_N, <- Hsecond_addr. }
  pose proof (scalar_read_fragment_at_width board (s, mem) (mid, mem) image_low va pa_low ai
    len (Z.of_nat len) _ eq_refl Hlow_run) as Hread_low_width.
  pose proof (scalar_read_fragment_at_width board (mid, mem) (high, mem) image_high high_va pa_high ai
    len_high (width - Z.of_nat len) _ Hlen_high_Z Hhigh_run) as Hread_high_width.
  rewrite Hsecond_addr in Hread_high_width.
  pose proof (scalar_read_fragment_payload_unsigned image_low pa_low len (Z.of_nat len) eq_refl) as Hlow_value.
  pose proof (scalar_read_fragment_payload_unsigned image_high pa_high len_high
    (width - Z.of_nat len) Hlen_high_Z) as Hhigh_value.
  assert (Hlen_bytes : Z.of_nat (length bytes_low) = Z.of_nat len).
  { unfold bytes_low. now rewrite length_mem_read_bytes. }
  destruct (scalar_virtual_load_two_ranges_agree board cfg translate_addr_direct cs priv tlb
    tlb_mid tlb' s mid high rom ram va pa_low pa_high w (Z.of_nat len) ai
    _ _ tpage tread_low tread_high
    (walk_low ++ reads_low) (walk_high ++ reads_high) bytes_low bytes_high
    Hfirst Hsplit Hactive Hpage Hsource_low_N Hsource_high_N
    Hread_low_width Hread_high_width Hlen_bytes Hlow_value Hhigh_value)
    as (pre & post & Hranges & Hvirtual).
  assert (Hsource : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) (LoadOk (bytes_low ++ bytes_high) tlb')).
  { unfold load_scalar_using. rewrite Hmis. exact Hranges. }
  assert (Hroute : bus_txns_step bus ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) sys sys).
  { eapply bus_txns_step_append; [exact Hroute_low | exact Hroute_high]. }
  assert (Hprojection : board_mmio_trace board ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)) = []).
  { transitivity (board_mmio_trace board (walk_low ++ reads_low) ++
      board_mmio_trace board (walk_high ++ reads_high)).
    - exact (board_mmio_trace_app board (walk_low ++ reads_low) (walk_high ++ reads_high)).
    - change (board_mmio_trace board (walk_low ++ reads_low) = []) in Hprojection_low.
      change (board_mmio_trace board (walk_high ++ reads_high) = []) in Hprojection_high.
      now rewrite Hprojection_low, Hprojection_high. }
  exists mid, high, ttrans_low, ttrans_high,
    (pre ++ tpage ++ tread_low ++ tread_high ++ post),
    reads_low, reads_high.
  exact (conj Htranslate_low (conj Htranslate_high
    (conj Htrace_low (conj Htrace_high (conj Hvirtual (conj Hsource
      (conj Hroute (conj Hprojection (conj Hhigh (conj Hcache_high Hframe)))))))))).
Qed.
