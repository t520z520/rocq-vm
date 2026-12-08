(** * Generated aligned CLINT access faults after successful paged translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus Sv39EquivPmpScan
  ScalarAccessFaultAddress ScalarAccessSourceGeometry ScalarAccessVirtualRead ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedSource ScalarAccessTranslatedAlignment ScalarAccessTrapHandler ClockBridge PCBridge
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessAlignedLoadPmpRun ScalarAccessDataPmaAccess
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadDevicePhysical ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintTranslatedAlignedLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma sail_vmem_read_aligned_fault_after_walk board pre translated mem mem' va pa w ai
    paged tpage ttrans tread taddr :
  let handle := sail_scalar_physical_effects board in
  let ctx := scalar_fault_context true false va (Sail.zeros' 5) in
  is_aligned va w = true ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) paged (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem') ttrans ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
    (translated, mem') (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (translated, mem') tread ->
  sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem') va (translated, mem') taddr ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem') trace.
Proof.
  intros handle ctx Halign Hgva Hpage Htranslate Hread Haddress.
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) va ai) (translated, mem')
    outcome (translated, mem') trace).
  { assert (Hctx : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context true false va ai Hgva). }
    unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa pa (width_bytes_Z w)
    ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) va outcome
    (pre, mem) (translated, mem') (translated, mem') (translated, mem') (translated, mem')
    ttrans tread taddr ttrap Htranslate Hread Haddress Htrap) as Hread_virtual.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite (scalar_virtual_ranges_aligned va w paged Halign) in Hplan.
    destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg pre).
  assert (Hpre : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (pre, mem) current (pre, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  eexists. exact (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai
    (pre, mem) (translated, mem') current paged first second outcome tpre tpage _
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpage Hread_virtual).
Qed.

Definition scalar_clint_translated_aligned_load_fault_cause pa w cs eff : Prop :=
  pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
  (pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
   scalar_clint_native_register_rejected pa w).

Definition scalar_clint_translated_aligned_load_fault_suffix pa w cs eff : list BusTxn :=
  if pmp_check (csr_pmp cs) eff pa w AccLoad
  then [scalar_clint_window_load_fault_txn pa w] else [].

Local Lemma scalar_clint_aligned_physical_load_rejected pa w cs priv (tlb : TlbState) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_native_register_rejected pa w ->
  scalar_clint_window pa (width_bytes_Z w) ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem eff Hreject Hwindow Hrem Hhart Hregions Hpmp Hlegal Hallow.
  assert (Hwidths : (w = W1 \/ w = W2) \/ (w = W4 \/ w = W8))
    by (destruct w; auto).
  destruct Hwidths as [Hnarrow | Hwide].
  - (* Translation is absent from the physical subrun. Reuse the narrow
       theorem with a witness CSR whose SATP alone is set to Bare. *)
    set (bare := match csr_write cs PrivM (Z_to_bv 12 0x180) (Z_to_bv 64 0) with
      | Some cs' => cs'
      | None => cs
      end).
    assert (Hpmp_bare : R_pmp bare s).
    { destruct Hpmp. constructor; assumption. }
    assert (Hbare : translation_active bare (effective_priv bare priv AccLoad) = false).
    { unfold translation_active.
      change (satp_mode (csr_satp bare)) with 0.
      rewrite andb_false_r. reflexivity. }
    destruct (scalar_exact_board_clint_narrow_window_checked_load_fault pa w bare priv tlb sys s
      Hnarrow Hwindow Hrem Hhart Hbare Hregions Hpmp_bare Hlegal Hallow) as (trace & Hread & _).
    exists trace. exact Hread.
  - exact (scalar_exact_board_clint_aligned_physical_read_device_fault pa w cs eff sys s
      Hwide Hreject Hwindow Hrem Hhart Hregions Hpmp Hlegal Hallow).
Qed.

Theorem scalar_exact_board_clint_translated_aligned_virtual_load_fault
    va pa w cs priv tlb tlb' walk sys sys' s translated ai tpage ttrans tfaultpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let mem' := mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') in
  let eff := effective_priv cs priv AccLoad in
  let ctx := scalar_fault_context true false va (Sail.zeros' 5) in
  let suffix := scalar_clint_translated_aligned_load_fault_suffix pa w cs eff in
  scalar_clint_window pa (width_bytes_Z w) ->
  scalar_clint_translated_aligned_load_fault_cause pa w cs eff ->
  is_aligned va w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys' ->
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
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem') trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (walk ++ suffix) (LoadFault ExcLoadAccessFault va tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys'.
Proof.
  intros mem mem' eff ctx suffix Hwindow Hcause Halign Hpriv Hgva Hsource Hwalk
    Hpage Htranslate Hfaultpage Hhart Hregions Hpmp Hlegal.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
    va walk pa tlb' w Hsource Halign) as Hpa_align.
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder pa w Hpa_align) as Hrem.
  assert (Hphysical : exists tread, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false) (translated, mem')
    (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (translated, mem') tread).
  { destruct Hcause as [Hdeny | (Hallow & Hreject)].
    - assert (Hsize : 0 < width_bytes_Z w <= 8).
      { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
      assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_mmio_attrs).
      { apply scalar_clint_window_pma; [lia|exact Hwindow|now left]. }
      destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated false pa
        (width_bytes_Z w) ltac:(lia) Hregions Hsize) as (tpma & Hchecked).
      change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
        pa (width_bytes_Z w) AccLoad false false = Some pma_mmio_attrs) in Hpma.
      assert (Hpma_run : scalar_data_pma_allows translated false pa (width_bytes_Z w)).
      { exists tpma. cbv beta iota zeta in Hchecked. now rewrite Hpma in Hchecked. }
      exact (sail_aligned_load_pmp_denied_from_board board (sys_rom sys') (sys_ram sys')
        cs translated eff pa w Hpa_align Hpma_run Hpmp Hlegal Hdeny).
    - exact (scalar_clint_aligned_physical_load_rejected pa w cs priv tlb sys' translated
        Hreject Hwindow Hrem Hhart Hregions Hpmp Hlegal Hallow). }
  destruct Hphysical as (tread & Hread).
  rewrite <- Hpriv in Hread.
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa
    (translated, mem') tfaultpage Hfaultpage) as Haddress.
  unfold scalar_fault_address in Haddress.
  rewrite Z.sub_diag, bv_add_Z_0 in Haddress.
  destruct (sail_vmem_read_aligned_fault_after_walk board s translated mem mem' va pa w ai
    true tpage ttrans tread tfaultpage Halign Hgva Hpage Htranslate Hread Haddress) as (trace & Hvirtual).
  assert (Hstart : bv_unsigned pa < 0x020C0000).
  { unfold scalar_clint_window in Hwindow.
    destruct w; cbv [width_bytes_Z width_bytes] in Hwindow; lia. }
  assert (Hend : 0x02000000 < bv_unsigned pa + width_bytes_Z w).
  { unfold scalar_clint_window in Hwindow.
    destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_clint_translated_aligned_load va pa w cs priv tlb tlb' walk sys sys'
    Hstart Hend Halign Hsource Hwalk) as (data & result & Hload & _ & Hbus & Hcase).
  cbv beta iota zeta in Hcase. fold eff in Hcase.
  exists trace. split; [exact Hvirtual|].
  unfold suffix, scalar_clint_translated_aligned_load_fault_suffix.
  destruct Hcause as [Hdeny | (Hallow & Hreject)].
  - rewrite Hdeny in Hcase |- *. destruct Hcase as [-> ->]. exact (conj Hload Hbus).
  - unfold scalar_clint_native_register_rejected in Hreject.
    rewrite Hallow, Hreject in Hcase. rewrite Hallow.
    destruct Hcase as [-> ->]. exact (conj Hload Hbus).
Qed.
