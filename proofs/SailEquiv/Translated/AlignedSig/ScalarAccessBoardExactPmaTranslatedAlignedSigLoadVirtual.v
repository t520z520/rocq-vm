(** * Generated aligned SIG version loads after a successful translation *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  MemComposition SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan
  ScalarAccessSourceGeometry ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslatedSigVersionLoadPhysical
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadSource BoardMmioTrace.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_aligned_sig_load_success
    va cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans :
  let pa := scalar_sig_version_load_pa in
  let w := W4 in
  let width := width_bytes_Z w in
  let payload : mword 32 := Z_to_bv 32 0x10001 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys' ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok payload) (translated, mem') trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ [scalar_sig_version_load_txn])
      (LoadOk (word_to_le_bytes w scalar_sig_version_load_value) tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      (walk ++ [scalar_sig_version_load_txn]) sys sys' /\
    board_mmio_trace board [scalar_sig_version_load_txn] = [scalar_sig_version_load_txn].
Proof.
  intros pa w width payload mem mem' eff Halign Hpriv Hsource Hwalk Hpage Htranslate
    Hhartid Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_sig_version_load_physical cs eff sys' translated
    Hhartid Hregions Hpmp Hlegal Hallow) as (tread & Hread).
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
  pose proof (scalar_exact_board_translated_aligned_sig_load_source va cs priv tlb tlb'
    walk sys sys' Halign Hsource Hwalk) as Hread_source.
  exists trace. split; [exact Hvirtual|].
  cbv beta iota zeta in Hread_source.
  unfold eff, pa, w in Hallow. now rewrite Hallow in Hread_source.
Qed.
