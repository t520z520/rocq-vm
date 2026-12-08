(** * Paged CLINT load faults in the first of two virtual ranges *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessFaultAddress
  ScalarAccessTrapHandler ClockBridge PCBridge ScalarAccessSourceGeometry
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedMisalignedLoadFirstSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangePhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_first_range_virtual_load_fault
    va pa w len second cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans tfaultpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let allowed := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  let suffix := if allowed then [scalar_clint_window_load_fault_txn pa chunk] else [] in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  scalar_clint_window pa (Z.of_nat len) ->
  scalar_aligned_odd_range pa len = false ->
  (allowed = true -> scalar_clint_native_register_rejected pa chunk) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem') true (translated, mem') tfaultpage ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem') trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys'.
Proof.
  intros mem mem' eff chunk allowed suffix Hmis Hactive Hplan Hsource Hwalk Hwindow Hnative Hreject
    Hpriv Hgva Hpage Htranslate Hfaultpage Hhart Hregions Hpmp Hlegal.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlength & _ & _).
  assert (Hlen : (1 <= len <= 8)%nat).
  { destruct w; cbv [width_bytes_Z width_bytes] in Hlength; lia. }
  assert (Hwidth : (width_bytes chunk <= len)%nat).
  { pose proof (scalar_uniform_width_covers pa len) as Hcover.
    cbv zeta in Hcover. fold chunk in Hcover.
    destruct (len / width_bytes chunk)%nat; cbn in Hcover; [lia | nia]. }
  destruct (scalar_exact_board_clint_first_range_physical_load_fault pa len cs eff sys' translated
    Hlen Hwindow Hnative Hregions Hpmp Hlegal Hhart Hreject) as (tread & Hread).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) (Z.of_nat len) false false false)
    (translated, mem') (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
    (translated, mem') tread) in Hread.
  rewrite <- Hpriv in Hread.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa
    (translated, mem') tfaultpage Hfaultpage) as Haddress.
  unfold scalar_fault_address in Haddress. rewrite Z.sub_diag, bv_add_Z_0 in Haddress.
  set (ctx := scalar_fault_context true false va (Sail.zeros' 5)).
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai) (translated, mem')
    outcome (translated, mem') trace).
  { assert (Hctx : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context true false va ai Hgva). }
    unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa (Z.of_nat len)
    ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome
    (s, mem) (translated, mem') (translated, mem') (translated, mem') (translated, mem')
    ttrans tread tfaultpage ttrap Htranslate Hread Haddress Htrap) as Hlow.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists trace, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  exists (tpre ++ tpage ++ (ttrans ++ tread ++ tfaultpage ++ ttrap)).
  split.
  - exact (sail_clint_translated_first_range_read_fault handle
      ltac:(intros T e [regs ram']; reflexivity) va w len second ai
      (s, mem) (translated, mem') current outcome tpre tpage _ Hplan Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hpage Hlow).
  - exact (scalar_clint_translated_first_load_access_fault va pa w len [second] cs priv tlb tlb'
      walk sys sys' Hmis Hactive Hplan Hsource Hwindow Hwidth Hnative Hreject Hwalk).
Qed.
