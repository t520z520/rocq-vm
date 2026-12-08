(** * A translated CLINT word load fragment that fails PMP or device decoding *)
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
  ScalarAccessBoardExactPmaClintTranslatedFirstLoadRangePhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_word_load_fault_fragment
    va pa cs eff sys sys' s translated ai ttrans tfaultpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  scalar_clint_window pa 4 ->
  scalar_uniform_width pa 4%nat = W4 ->
  (pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
    scalar_clint_native_register_rejected pa W4) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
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
      (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem') trace.
Proof.
  intros mem mem' Hwindow Hwidth Hreject Hpriv Hgva Htranslate Hfaultpage Hhart Hregions Hpmp Hlegal.
  assert (Hnative : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. cbn. now rewrite Bool.andb_false_r. }
  destruct (scalar_exact_board_clint_first_range_physical_load_fault pa 4 cs eff sys' translated
    ltac:(lia) Hwindow Hnative Hregions Hpmp Hlegal Hhart
    ltac:(now rewrite Hwidth)) as (tread & Hread).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) 4 false false false)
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
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa 4
    ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome
    (s, mem) (translated, mem') (translated, mem') (translated, mem') (translated, mem')
    ttrans tread tfaultpage ttrap Htranslate Hread Haddress Htrap) as Hlow.
  exists (ttrans ++ tread ++ tfaultpage ++ ttrap).
  exact Hlow.
Qed.
