(** * A translated boot ROM low word and CLINT high word from actual source walks *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessSourceBoardMacro
  ScalarAccessReadRam ScalarAccessBoardExactPmaTranslatedBootRomEndLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomEndLoadPhysical
  ScalarAccessBoardExactPmaTranslatedMmioProjection SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_boot_rom_end_load_fragment
    cs priv tlb tlb_mid s mid sys va ai walk_low ttrans_low :
  let pa := scalar_boot_rom_end_load_pa in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := bus_route_step board (MasterHart 0) in
  let eff := effective_priv cs priv AccLoad in
  let reads_low := [scalar_boot_rom_end_load_txn sys] in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (mid, mem) ttrans_low ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  R_pmp cs mid ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  exists tread_low,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, 4%nat)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes rom pa 4) tlb_mid) /\
    bus_txns_step bus (walk_low ++ reads_low) sys sys /\
    board_mmio_trace board (walk_low ++ reads_low) = [] /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload rom pa 4)) (mid, mem)
      (ttrans_low ++ (tread_low ++ [])).
Proof.
  intros pa ram rom mem bus eff reads_low Hai Hsrc_low Htranslate_low
    Hhartid Hregions Hhtif Hpmp Hlegal Hallow_low Hsingle Hram_low.
  destruct (scalar_exact_board_boot_rom_end_load_physical cs eff sys mid Hhartid
    Hregions Hhtif Hpmp Hlegal Hallow_low) as [tread_low Hread_low].
  set (payload_low := scalar_ram_read_payload rom scalar_boot_rom_end_load_pa 4).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr scalar_boot_rom_end_load_pa) 4 false false false)
    (mid, mem) (Values.Ok payload_low) (mid, mem) tread_low) in Hread_low.
  assert (Hlow_run : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr scalar_boot_rom_end_load_pa, payload_low)) (mid, mem)
    (ttrans_low ++ (tread_low ++ []))).
  { unfold Sail.translate_and_read_value.
    rewrite Hai.
    eapply sail_run_bind with (tr1 := ttrans_low) (tr2 := tread_low ++ []); [exact Htranslate_low|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread_low) (tr2 := []); [exact Hread_low|constructor]. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va scalar_boot_rom_end_load_pa
    AccLoad walk_low sys Hsingle Hsrc_low Hram_low) as Hroute_low_walk.
  destruct (scalar_exact_board_translated_boot_rom_end_load_source va cs priv tlb tlb_mid walk_low
    sys sys Hsrc_low Hallow_low Hroute_low_walk) as (Hsource_low & Hroute_low & Hproject_low).
  assert (Hprojection_low : board_mmio_trace board (walk_low ++ reads_low) = []).
  { transitivity (board_mmio_trace board reads_low).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb_mid va
        scalar_boot_rom_end_load_pa AccLoad walk_low reads_low ram Hsrc_low Hram_low).
    - exact Hproject_low. }
  exists tread_low.
  exact (conj Hsource_low (conj Hroute_low (conj Hprojection_low Hlow_run))).
Qed.
