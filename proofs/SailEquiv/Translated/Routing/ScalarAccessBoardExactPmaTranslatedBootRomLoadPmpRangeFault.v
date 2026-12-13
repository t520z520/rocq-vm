(** * A paired translated boot ROM range with a first denied PMP chunk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan RamChunks ScalarAccessSailPma
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessReadRangeFaultPartition ScalarAccessPmpLoadRangeFault
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBootRomLoadPmpRangeFault
  ScalarAccessBoardExactPmaBootRomLoadPmpRangeFaultSource.

From RocqVMProofs.SailEquiv Require Import BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedMmioProjection.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_boot_rom_load_fragment_pmp_denied
    cs priv tlb tlb' s translated sys va pa fault len rest ai walk ttrans tfaultpage :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let bus := bus_route_step board (MasterHart 0) in
  let eff := effective_priv cs priv AccLoad in
  let width := Z.of_nat len in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccLoad false false = Some pma_rom_attrs ->
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step ram_bus walk ram ram ->
  bus_txns_step bus walk sys sys ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists reads prefix_len trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = [] /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes (sys_rom sys) pa prefix_len) /\
    (prefix_len <= len)%nat /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg ram mem handle ram_bus bus eff width target ctx outcome Hlen
    Htable Hhtif Hpriv Hgva Hpmp Hlegal Hpma Hrange Hnowrap Hdenied Hsource Hram_walk
    Hbus Htranslate Hfaultpage.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000).
  { split; [reflexivity | apply Z.le_refl]. }
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree 0x80000000 Hsize)). }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (bv_unsigned pa + width <= 0x2000) in Hhi.
    assert (Hwidth : 0 < width) by (unfold width; clear - Hlen; lia).
    clear - Hhi Hwidth. lia. }
  destruct (scalar_exact_board_boot_rom_read_pmp_fault_source translate_addr_direct
    cs priv tlb tlb' sys va pa len rest walk fault Hsource Hpma Hlen Hdenied Hrange Hnowrap)
    as (reads & prefix_len & Hranges & Hchunks & Hreads & Hempty & Hbytes & Hprefix).
  destruct (scalar_exact_board_boot_rom_load_pmp_range_fault_agrees translate_addr_direct
    cs priv tlb tlb' translated (sys_rom sys) ram va pa fault len walk reads
    Hlen Hsource Hpma Hdenied Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif)
    as (tread & _ & Hphysical).
  change (sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
    (translated, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
    (translated, mem) tread) in Hphysical.
  rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault
    (translated, mem) tfaultpage Hfaultpage) as Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) target ai = ctx).
  { exact (scalar_fault_mem_context true false target ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  exists reads, prefix_len, (ttrans ++ tread ++ tfaultpage ++ ttrap).
  split; [exact Hranges|].
  split; [eapply bus_txns_step_append; eassumption|].
  split.
  { transitivity (board_mmio_trace board reads).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb'
        va pa AccLoad walk reads ram Hsource Hram_walk).
    - exact Hempty. }
  split; [exact Hbytes|]. split; [exact Hprefix|].
  exact (sail_translate_and_read_scalar_physical_fault handle va pa fault width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) target outcome (s, mem) (translated, mem) (translated, mem)
    (translated, mem) (translated, mem) ttrans tread tfaultpage ttrap Htranslate Hphysical Haddress Htrap).
Qed.
