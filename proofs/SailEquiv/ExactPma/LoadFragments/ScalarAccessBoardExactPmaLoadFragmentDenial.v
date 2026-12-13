(** * Exact PMA denial of an ordinary LOAD fragment *)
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
  ScalarAccessVirtualReadSplitFault ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

(** The exception at the first priority check is independent of the PMP
    decision. Both outcomes return a load access fault at the fragment PA. *)
Theorem sail_exact_board_load_fragment_pma_denied ram_size rom ram cs s eff pa width :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_range cfg pa width AccLoad false false = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) width false false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board cfg mem handle Hsize Hwidth Htable Hpma_denied Hrel Hlegal.
  assert (Hbound : 0 <= width < bv_modulus 64).
  { change (0 <= width < 18446744073709551616). lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s false pa width
    Hsize Htable Hwidth) as [tpma Hpma].
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (ST.Load ST.Data) ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width AccLoad false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info
         (if Sail.is_aligned_paddr (ST.Physaddr pa) width then ST.CannotSplit else ST.CanSplit) 0)
     | None => Values.Err (ST.E_Load_Access_Fault tt)
     end) s tpma) in Hpma.
  rewrite Hpma_denied in Hpma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma_run.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width eff
    AccLoad Hrel Hlegal Hbound) as [tpmp Hscan].
  set (allow := pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) width AccLoad all_pmp_indices).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad allow) (s, mem) tpmp) in Hscan.
  pose proof (sail_pma_fault_checks_pmp handle (ST.Physaddr pa) width (ST.Load ST.Data)
    ST.PBMT_PMA (pmp_sail_priv eff) false (s, mem) (s, mem) (s, mem)
    (ST.E_Load_Access_Fault tt) _ tpma tpmp Hpma_run Hscan) as Hcheck.
  assert (Hresult :
    (match scalar_pmp_result AccLoad allow with
      | Some fault => fault
      | None => ST.E_Load_Access_Fault tt
    end) = ST.E_Load_Access_Fault tt) by (destruct allow; reflexivity).
  rewrite Hresult in Hcheck.
  exists (tpma ++ tpmp).
  exact (sail_checked_scalar_load_pma_fault board _ _ _ _ _ _ _ _ _ Hcheck).
Qed.

(** A translated, denied fragment returns only the served translation's walk.
    The fault uses that fragment's virtual start and commits its translation
    cache update. The remaining source ranges are never traversed. *)
Theorem scalar_exact_board_load_fragment_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa len rest ai walk ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let width := Z.of_nat len in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa width AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb ((va, len) :: rest)
      walk (LoadFault ExcLoadAccessFault va tlb') /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle eff width ctx outcome Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal
    Hpma Hsource Htranslate Hfaultpage.
  destruct (sail_exact_board_load_fragment_pma_denied ram_size rom ram cs translated eff pa width
    Hsize Hwidth Htable Hpma Hpmp Hlegal) as [tchecked Hchecked].
  destruct (ScalarAccessVirtualPmaDenial.scalar_mem_read_fault_from_checked
    handle (pmp_sail_priv eff) pa width (translated, mem) (translated, mem) tchecked Hchecked)
    as [tread Hread].
  rewrite <- Hpriv in Htranslate, Hread.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem)
    tfaultpage Hfaultpage) as Haddress.
  unfold scalar_fault_address in Haddress. rewrite Z.sub_diag, bv_add_Z_0 in Haddress.
  assert (Hctx : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
  { exact (scalar_fault_mem_context true false va ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  exists (ttrans ++ tread ++ tfaultpage ++ ttrap).
  split.
  - eapply ScalarReadRangesPmaFault; eassumption.
  - split.
    + exact (scalar_direct_success_translation_load_store_trace
        cfg cs tlb priv AccLoad va walk pa tlb' Hsource).
    + exact (sail_translate_and_read_scalar_physical_fault handle va pa pa width ai ST.PBMT_PMA tt
        (ST.E_Load_Access_Fault tt) va outcome (s, mem) (translated, mem) (translated, mem)
        (translated, mem) (translated, mem) ttrans tread tfaultpage ttrap Htranslate Hread Haddress Htrap).
Qed.

(** In a split LOAD, low-fragment denial stops the generated virtual access
    before its high translation and retains the successful low translation. *)
Theorem scalar_exact_board_two_fragment_load_low_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa w first ai walk
    tpaging ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa first AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff width second va_high ctx outcome Hsize Hfirst Hsplit Hactive Htable
    Hpriv Hgva Hpmp Hlegal Hpma Hsource Hbus Hpaging Htranslate Hfaultpage.
  assert (Hbound : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  assert (Hsource_pma : pma_check_range cfg pa (Z.of_nat (Z.to_nat first)) AccLoad false false = None)
    by now rewrite Hlen.
  destruct (scalar_exact_board_load_fragment_pma_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa (Z.to_nat first)
    [(va_high, Z.to_nat second)] ai walk ttrans tfaultpage
    Hsize ltac:(rewrite Hlen; lia) Htable Hpriv Hgva Hpmp Hlegal Hsource_pma Hsource Htranslate Hfaultpage)
    as (tlow & Hranges & Hsuccess & Hlow).
  rewrite Hlen in Hlow.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists (pre ++ tpaging ++ tlow). split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w walk (LoadFault ExcLoadAccessFault va tlb') eq_refl Hmisaligned)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) walk
      (LoadFault ExcLoadAccessFault va tlb')).
    rewrite Hactive, Hplan. exact Hranges.
  - split; [exact Hbus|]. split; [exact Hsuccess|].
    exact (sail_vmem_read_addr_two_fragments_low_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first
      (s, mem) (translated, mem) current outcome pre tpaging tlow
      Hfirst Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaging Hlow).
Qed.
