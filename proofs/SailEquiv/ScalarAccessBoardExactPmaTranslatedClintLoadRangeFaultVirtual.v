(** * A paired translated CLINT range that faults at its first physical check *)
From Stdlib Require Import List ZArith Lia Bool Arith.PeanoNat.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan RamChunks ScalarAccessSailPma ScalarAccessSourceGeometry
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedClintLoadRangeFaultSource
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangePhysical
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangeNonstandardPhysical.

From RocqVMProofs.SailEquiv Require Import BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedMmioProjection.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_clint_load_range_fault
    cs priv tlb tlb' s translated sys va pa len ai walk ttrans tfaultpage :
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
  let chunk := scalar_uniform_width pa len in
  let odd := scalar_aligned_odd_range pa len in
  let allowed := negb odd && pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let reads := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  (1 <= len <= 8)%nat ->
  scalar_clint_window pa width ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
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
  exists trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)]
      (walk ++ reads) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = reads /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg ram mem handle ram_bus bus eff width ctx outcome chunk odd allowed reads
    Hlen Hrange Hreject Htable Hhart Hpriv Hgva Hpmp Hlegal Hsource Hram_walk Hbus Htranslate Hfaultpage.
  assert (Hwidth : (width_bytes chunk <= len)%nat).
  { pose proof (scalar_uniform_width_covers pa len) as Hcover.
    change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcover.
    destruct (Nat.le_gt_cases (width_bytes chunk) len) as [Hle | Hgt]; [exact Hle|].
    rewrite Nat.div_small in Hcover by exact Hgt.
    clear - Hcover Hlen. cbn in Hcover. lia. }
  destruct (scalar_exact_board_translated_clint_load_range_fault_source va pa len cs priv tlb tlb'
    walk sys sys Hsource Hrange Hwidth Hreject Hbus) as (Hranges & Hroute).
  assert (Hphysical_check : exists tread, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
    (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
    (translated, mem) tread).
  { destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
    - exact (scalar_exact_board_clint_first_range_nonstandard_physical_load_fault
        pa len cs eff sys translated Hlen Hrange Hodd Htable Hpmp Hlegal Hhart).
    - apply (scalar_exact_board_clint_first_range_physical_load_fault
        pa len cs eff sys translated Hlen Hrange Hodd Htable Hpmp Hlegal Hhart).
      intro Hallow. apply Hreject. unfold allowed, odd.
      try rewrite Hodd. exact Hallow. }
  destruct Hphysical_check as (tread & Hphysical).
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
  exists (ttrans ++ tread ++ tfaultpage ++ ttrap).
  split; [exact Hranges|]. split; [exact Hroute|].
  split.
  { unfold reads, allowed, odd.
    destruct (scalar_aligned_odd_range pa len).
    - cbn [negb andb]. rewrite app_nil_r.
      pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb'
        va pa AccLoad walk [] ram Hsource Hram_walk) as Hempty.
      now rewrite app_nil_r in Hempty.
    - cbn [negb andb].
      apply (scalar_exact_board_clint_translated_load_fault_projection cs priv tlb tlb'
        va pa chunk walk ram Hsource Hram_walk).
      unfold scalar_clint_window in *. unfold width_bytes_Z. lia. }
  exact (sail_translate_and_read_scalar_physical_fault handle va pa pa width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) va outcome (s, mem) (translated, mem) (translated, mem)
    (translated, mem) (translated, mem) ttrans tread tfaultpage ttrap Htranslate Hphysical Haddress Htrap).
Qed.
