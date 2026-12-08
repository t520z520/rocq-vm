(** * Successful generated CLINT reads after a successful paged translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan ScalarAccessSourceGeometry ClintEquiv_Profile
  ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad ScalarAccessAlignedSource ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoad
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoadSuccessPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_translated_aligned_virtual_load_success
    va pa w cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  scalar_clint_window pa width ->
  ~ scalar_clint_native_register_rejected pa w ->
  is_aligned va w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys' ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys') translated ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists payload trace,
    let v := bv_zero_extend 64 payload in
    let txns := walk ++ [(BusLoad pa w RData, BusOk v)] in
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem') trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns
      (LoadOk (word_to_le_bytes w v) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys' /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys') =
      (BusOk v, sys_clint sys').
Proof.
  intros mem mem' eff width Hwindow Haccepted Halign Hpriv Hsource Hwalk
    Hpage Htranslate Hhart Hclint Hregions Hpmp Hlegal Hallow.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
    va walk pa tlb' w Hsource Halign) as Hpa_align.
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder pa w Hpa_align) as Hrem.
  destruct (scalar_exact_board_clint_aligned_physical_load_success pa w cs eff sys' translated
    Hwindow Hrem Haccepted Hhart Hclint Hregions Hpmp Hlegal Hallow)
    as (payload & tread & Hread & Hresponse).
  change (sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
    (ST.Physaddr pa) width false false false) (translated, mem') (Values.Ok payload)
    (translated, mem') tread) in Hread.
  rewrite <- Hpriv in Hread.
  assert (Hvalue : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) (translated, mem') (ttrans ++ (tread ++ []))).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind with (tr1 := ttrans) (tr2 := tread ++ []); [exact Htranslate|].
    cbn beta iota zeta.
    eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hread|constructor]. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan.
    destruct (true && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (before := ST.register_lookup reg s).
  set (after := ST.register_lookup reg translated).
  assert (Hbefore : exists t, sail_run handle (ST.Defs.read_reg reg) (s, mem) before (s, mem) t).
  { eexists. econstructor; [reflexivity|constructor]. }
  assert (Hafter : exists t, sail_run handle (ST.Defs.read_reg reg)
    (translated, mem') after (translated, mem') t).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hbefore as (tbefore & Hbefore).
  destruct Hafter as (tafter & Hafter).
  destruct (sail_vmem_read_addr_single_fragment handle ltac:(intros T e [regs physical]; reflexivity)
    (ST.Virtaddr va) w ai (ST.Physaddr pa) payload (s, mem) (translated, mem') before after true first second
    tbefore tpage (ttrans ++ (tread ++ [])) tafter Hbefore
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hsingle Hpage Hvalue
    Hafter ltac:(apply MemComposition.memory_trigger_after_disabled)) as (trace & Hvirtual & _).
  assert (Hstart : bv_unsigned pa < 0x020C0000).
  { unfold scalar_clint_window in Hwindow. destruct w; cbv [width width_bytes_Z width_bytes] in Hwindow; lia. }
  assert (Hend : 0x02000000 < bv_unsigned pa + width_bytes_Z w).
  { unfold scalar_clint_window in Hwindow. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_clint_translated_aligned_load va pa w cs priv tlb tlb' walk sys sys'
    Hstart Hend Halign Hsource Hwalk) as (suffix & result & Hload & _ & Hbus & Hcase).
  cbv beta iota zeta in Hcase. fold eff in Hcase.
  rewrite Hallow in Hcase.
  destruct (sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w)
    as [native |] eqn:Hdecode.
  2: { exact (False_rect _ (Haccepted Hdecode)). }
  destruct Hcase as (value & Hactual & -> & ->).
  assert (Hsame : value = bv_zero_extend 64 payload) by congruence.
  subst value. exists payload, trace. exact (conj Hvirtual (conj Hload (conj Hbus Hresponse))).
Qed.
