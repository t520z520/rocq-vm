(** * A misaligned STORE stops at an initial RAM PMP denial *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge MemComposition SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan ScalarAccessOrdinaryTrapHandler ScalarAccessVirtualWrite
  ScalarAccessVirtualSplitStoreLowFault ScalarAccessSourceGeometry ScalarAccessMisalignedRam
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPma ScalarAccessBoardExactPmaStoreFragmentPmpDenial.

Import ListNotations.
Open Scope Z_scope.

(** The first virtual fragment translates but the physical announce phase
    fails before committing bytes. Both models retain the successful
    translation's TLB and use the exact denied chunk's virtual address. *)
Theorem scalar_exact_board_misaligned_store_initial_pmp_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa fault w first ai
    (data : mword (8 * width_bytes_Z w)) walk tpaging ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let paged := translation_active cs eff in
  let width := width_bytes_Z w in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let second := width - first in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  ((paged = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges paged va w = [(va, width_bytes w)])) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) paged (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) paged (translated, mem) tfaultpage ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff paged width bytes second target ctx outcome Hsize Hmisalign
    Hplan Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Hbus Hpaging Htranslate Hfaultpage.
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  pose proof (scalar_direct_success_translation_load_store_trace
    cfg cs tlb priv AccStore va walk pa tlb' Hsource) as Htrace.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  assert (Hstore : forall len rest,
    scalar_virtual_ranges paged va w = (va, len) :: rest ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs ->
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault ->
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb')).
  { intros len rest Hshape Hallow Hdeny.
    apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w bytes walk (StoreFault ExcStoreAccessFault target [] tlb') eq_refl Hmisalign)).
    change (scalar_write_ranges translate_addr_direct cfg cs priv []
      tlb (scalar_virtual_ranges paged va w) bytes walk (StoreFault ExcStoreAccessFault target [] tlb')).
    rewrite Hshape. unfold target.
    eapply ScalarWriteRangesPmpFault with (attrs := pma_ram_attrs); eassumption. }
  destruct Hplan as [(Hactive & Hfirst & Hsplit) | (Hfirst & Hsingle)].
  - destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hshape).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite Hsecond in Hshape. change (true && true)%bool with true in Hshape.
    destruct (scalar_exact_board_translated_store_fragment_pmp_denied
      ram_size cs priv tlb tlb' s translated rom ram va pa fault first ai
      (scalar_virtual_store_piece width data 0 first) walk ttrans tfaultpage
      Hsize ltac:(lia) Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Htranslate Hfaultpage)
      as (tlow & Hpma & Hlow).
    assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb')).
    { apply (Hstore (Z.to_nat first) [(@add_vec_int 64 va first, Z.to_nat second)]).
      - rewrite Hactive. exact Hshape.
      - exact Hpma.
      - exact Hdenied. }
    rewrite Hactive in Hpaging.
    exists (pre ++ tpaging ++ tlow). split; [exact Hsource_store|].
    split; [exact Hbus|]. split; [exact Htrace|].
    exact (sail_vmem_write_addr_two_fragments_low_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first data
      (s, mem) (translated, mem) current outcome pre tpaging tlow Hfirst Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaging Hlow).
  - rewrite Hfirst in Hrange, Hdenied.
    destruct (scalar_exact_board_translated_store_fragment_pmp_denied
      ram_size cs priv tlb tlb' s translated rom ram va pa fault width ai data walk ttrans tfaultpage
      Hsize Hwidth Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Htranslate Hfaultpage)
      as (tfragment & Hpma & Hfragment).
    assert (Hlen : Z.to_nat width = width_bytes w) by apply Nat2Z.id.
    rewrite Hlen in Hpma, Hdenied.
    assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb')).
    { exact (Hstore (width_bytes w) [] Hsingle Hpma Hdenied). }
    destruct (sail_scalar_virtual_ranges_agree va paged w) as (a & b & Hsplit & Hshape).
    assert (Hnosplit : (paged && (b >? 0))%bool = false).
    { rewrite Z.gtb_ltb. rewrite Hsingle in Hshape.
      destruct (paged && (0 <? b))%bool; [discriminate Hshape|reflexivity]. }
    destruct (sail_vmem_write_addr_single_fragment handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai data (s, mem) (translated, mem)
      current paged a b pre tpaging tfragment Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hnosplit Hpaging Hfragment) as (trace & Hvirtual & _).
    exists trace. exact (conj Hsource_store (conj Hbus (conj Htrace Hvirtual))).
Qed.
