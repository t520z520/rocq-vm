(** * Exact PMA denial of an ordinary STORE at its initial fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed Sv39EquivPmpScan ScalarAccessPmpScan
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessSailPmaFault ScalarAccessPmaRangeComposition ScalarAccessVirtualPmaDenial
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessVirtualWrite ScalarAccessVirtualSplitStoreLowFault ScalarAccessSourceRamTrace
  ScalarAccessAlignedStorePmpRun.

Import ListNotations.
Open Scope Z_scope.

(** The exception at the first priority check is independent of the PMP
    decision. Both outcomes return a store access fault at the fragment PA. *)
Theorem sail_exact_board_store_fragment_pma_denied ram_size rom ram cs s eff pa width :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_range cfg pa width AccStore false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
        (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle Hsize Hwidth Htable Hpma_denied Hrel Hlegal.
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616). lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s true pa width
    Hsize Htable Hwidth) as [tpma Hpma].
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.Store ST.Data) ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width AccStore false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info
         (if Sail.is_aligned_paddr (ST.Physaddr pa) width then ST.CannotSplit else ST.CanSplit) 0)
     | None => Values.Err (ST.E_SAMO_Access_Fault tt)
     end) s tpma) in Hpma.
  rewrite Hpma_denied in Hpma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_run.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width eff
    AccStore Hrel Hlegal Hbound) as [tpmp Hscan].
  set (allow := pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccStore all_pmp_indices).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore allow) (s, mem) tpmp) in Hscan.
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width (ST.Store ST.Data)
    ST.PBMT_PMA (pmp_sail_priv eff) false (s, mem) (s, mem) (s, mem)
    (ST.E_SAMO_Access_Fault tt) _ tpma tpmp Hpma_run Hscan) as Hcheck.
  assert (Hresult :
    (match scalar_pmp_result AccStore allow with
      | Some fault => fault
      | None => ST.E_SAMO_Access_Fault tt
    end) = ST.E_SAMO_Access_Fault tt) by (destruct allow; reflexivity).
  rewrite Hresult in Hcheck.
  exists (tpma ++ tpmp).
  exact (sail_scalar_store_pma_fault board _ _ _ _ _ _ _ _ _ Hcheck).
Qed.

(** Denial during the write announcement keeps the translated register state
    and the original RAM. The exception names the virtual fragment start. *)
Theorem scalar_exact_board_translated_store_fragment_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa width ai
    (data : mword (8 * width)) walk ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccStore in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccStore false false = None ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) tfaultpage ->
  exists trace,
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle eff ctx outcome Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal
    Hpma Hsource Htranslate Hfaultpage.
  destruct (sail_exact_board_store_fragment_pma_denied ram_size rom ram cs translated eff pa width
    Hsize Hwidth Htable Hpma Hpmp Hlegal) as [tannounce Hannounce].
  rewrite <- Hpriv in Htranslate, Hannounce.
  assert (Haddr : exists taddr, sail_run handle
      (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hpaged.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tfaultpage Hfaultpage) as Hfaultaddr.
      unfold scalar_fault_address in Hfaultaddr.
      rewrite Z.sub_diag, bv_add_Z_0 in Hfaultaddr. eauto.
    - assert (Hpa : pa = va).
      { inversion Hsource; subst; [reflexivity| |].
        all: match goal with
        | Hactive : translation_active _ _ = true |- _ =>
            assert (Hnot : translation_active cs eff <> true) by congruence;
            exact (False_rect _ (Hnot Hactive))
        end. }
      subst pa. exact (sail_bare_aligned_store_fault_address board translated mem ai va
        tfaultpage Hfaultpage). }
  destruct Haddr as [taddr Haddr].
  assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx).
  { exact (scalar_fault_mem_context false false va ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  exists (ttrans ++ tannounce ++ taddr ++ ttrap).
  exact (sail_translate_and_write_scalar_announce_fault handle va pa pa width data ai
    ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) va outcome (s, mem)
    (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tannounce taddr ttrap Htranslate Hannounce Haddr Htrap).
Qed.

(** Cover one-fragment Bare or paged STORE and the first fragment of a
    paged split STORE. No write transaction precedes this fault. *)
Theorem scalar_exact_board_misaligned_store_initial_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa w first ai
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
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  ((paged = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges paged va w = [(va, width_bytes w)])) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa first AccStore false false = None ->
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
      (StoreFault ExcStoreAccessFault va [] tlb') /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff paged width bytes second ctx outcome Hsize Hmisalign
    Hplan Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Hbus Hpaging Htranslate Hfaultpage.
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
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None ->
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb')).
  { intros len rest Hshape Hdeny.
    apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w bytes walk (StoreFault ExcStoreAccessFault va [] tlb') eq_refl Hmisalign)).
    change (scalar_write_ranges translate_addr_direct cfg cs priv []
      tlb (scalar_virtual_ranges paged va w) bytes walk (StoreFault ExcStoreAccessFault va [] tlb')).
    rewrite Hshape. eapply ScalarWriteRangesPmaFault; eassumption. }
  destruct Hplan as [(Hactive & Hfirst & Hsplit) | (Hfirst & Hsingle)].
  - destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hshape).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite Hsecond in Hshape. change (true && true)%bool with true in Hshape.
    assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb')).
    { apply (Hstore (Z.to_nat first) [(@add_vec_int 64 va first, Z.to_nat second)]).
      - rewrite Hactive. exact Hshape.
      - now rewrite Z2Nat.id by lia. }
    destruct (scalar_exact_board_translated_store_fragment_pma_denied
      ram_size cs priv tlb tlb' s translated rom ram va pa first ai
      (scalar_virtual_store_piece width data 0 first) walk ttrans tfaultpage
      Hsize ltac:(lia) Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Htranslate Hfaultpage)
      as (tlow & Hlow).
    rewrite Hactive in Hpaging.
    exists (pre ++ tpaging ++ tlow). split; [exact Hsource_store|].
    split; [exact Hbus|]. split; [exact Htrace|].
    exact (sail_vmem_write_addr_two_fragments_low_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first data
      (s, mem) (translated, mem) current outcome pre tpaging tlow Hfirst Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaging Hlow).
  - rewrite Hfirst in Hpma.
    assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb')).
    { exact (Hstore (width_bytes w) [] Hsingle Hpma). }
    destruct (scalar_exact_board_translated_store_fragment_pma_denied
      ram_size cs priv tlb tlb' s translated rom ram va pa width ai data walk ttrans tfaultpage
      Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Htranslate Hfaultpage)
      as (tfragment & Hfragment).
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
