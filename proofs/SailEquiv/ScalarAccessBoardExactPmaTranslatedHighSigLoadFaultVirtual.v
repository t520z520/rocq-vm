(** * A paired translated short load rejected at the SIG version register *)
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
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedHighSigLoadFaultSource
  ScalarAccessBoardExactPmaTranslatedHighSigLoadFaultPhysical.

From RocqVMProofs.SailEquiv Require Import BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedMmioProjection.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_short_sig_load_fragment_fault
    cs priv tlb tlb' s translated sys va len ai walk ttrans tfaultpage :
  let pa := scalar_sig_version_load_pa in
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let bus := bus_route_step board (MasterHart 0) in
  let eff := effective_priv cs priv AccLoad in
  let width := Z.of_nat len in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  (1 <= len <= 7)%nat ->
  len <> 4%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step ram_bus walk ram ram ->
  bus_txns_step bus walk sys sys ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists (permitted : bool) suffix trace,
    let fragment_width := scalar_uniform_width pa len in
    let reads := if permitted then [(BusLoad pa fragment_width RData, BusFault)] else [] in
    scalar_physical_checks cs eff AccLoad pa len pma_mmio_attrs =
      (pa, fragment_width, permitted) :: suffix /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)]
      (walk ++ reads) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = reads /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros pa board cfg ram mem handle ram_bus bus eff width ctx outcome Hlen
    Hnot Htable Hhart Hpriv Hgva Hpmp Hlegal Hsource Hram_walk Hbus Htranslate Hfaultpage.
  destruct (scalar_exact_board_short_high_sig_load_fault_source cs priv tlb tlb'
    va len walk sys sys Hlen Hnot Hsource Hbus) as
    (permitted & suffix & Hchecks & Hranges & Hroute & Hempty).
  destruct (scalar_exact_board_short_sig_load_physical_fault len cs eff sys translated
    Hlen Hnot Htable Hpmp Hlegal Hhart) as (tread & Hphysical).
  change (sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
    (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
    (translated, mem) tread) in Hphysical.
  rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa
    (translated, mem) tfaultpage Hfaultpage) as Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
  { exact (scalar_fault_mem_context true false va ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  assert (Hsame : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
  rewrite Hsame in Haddress.
  exists permitted, suffix, (ttrans ++ tread ++ tfaultpage ++ ttrap).
  split; [exact Hchecks|]. split; [exact Hranges|]. split; [exact Hroute|].
  split.
  { transitivity (board_mmio_trace board
      (if permitted then [(BusLoad pa (scalar_uniform_width pa len) RData, BusFault)] else [])).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb'
        va pa AccLoad walk _ ram Hsource Hram_walk).
    - exact Hempty. }
  exact (sail_translate_and_read_scalar_physical_fault handle va pa pa width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) va outcome (s, mem) (translated, mem) (translated, mem)
    (translated, mem) (translated, mem) ttrans tread tfaultpage ttrap Htranslate Hphysical Haddress Htrap).
Qed.
