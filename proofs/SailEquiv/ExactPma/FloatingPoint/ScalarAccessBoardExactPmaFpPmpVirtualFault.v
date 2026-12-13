(** * Package an aligned FP PMP fault as a Sail virtual-read fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessAlignedLoadPmpRun ClockBridge PCBridge
  MemComposition ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessVirtualRead ScalarAccessReadFaultSubruns
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPma
  PmpEquiv HartStateEquiv Sv39EquivPmpScan ScalarAccessOrdinaryTrapHandler
  ScalarAccessPaging
  SailRunDeterminism RamChunks ScalarAccessSailPma
  ScalarAccessReadRangeFaultPartition ScalarAccessPmpLoadRangeFault
  ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaFpAlignedLoadPmpWitness.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** Generalized counterpart of [sail_vmem_read_aligned_load_pmp_denied]:
    the first denied physical byte can be inside the aligned access, so the
    address exception returns the translated byte offset. *)
Theorem sail_vmem_read_aligned_load_pmp_denied_at
    board pre translated rom ram va pa fault target w ai paged
    tpage ttrans tread taddr :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let ctx := scalar_fault_context true false target (Sail.zeros' 5) in
  is_aligned va w = true ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) paged (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai)) (pre, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA
      (ST.AccessInfo_eff_privilege ai) (ST.Physaddr pa) (width_bytes_Z w)
      false false false)
    (translated, mem)
    (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
    (translated, mem) tread ->
  sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa)
      (ST.Physaddr fault)) (translated, mem) target (translated, mem) taddr ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (pre, mem)
    (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
      ctx, sail_pc translated))) (translated, mem) trace.
Proof.
  intros mem handle ctx Halign Hgva Hpage Htranslate Hread Haddress.
  set (outcome := ST.Trap
    (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  assert (Htrap : exists trace, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) trace).
  { assert (Hctx : Sail.mem_exception_context
      (ST.E_Load_Access_Fault tt) target ai = ctx).
    { exact (scalar_fault_mem_context true false target ai Hgva). }
    unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity |].
    econstructor; [reflexivity | constructor]. }
  destruct Htrap as [ttrap Htrap].
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa fault
    (width_bytes_Z w) ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) target
    outcome (pre, mem) (translated, mem) (translated, mem) (translated, mem)
    (translated, mem) ttrans tread taddr ttrap Htranslate Hread Haddress Htrap)
    as Hread_virtual.
  destruct (sail_scalar_virtual_ranges_agree va paged w)
    as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb.
    rewrite (scalar_virtual_ranges_aligned va w paged Halign) in Hplan.
    destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg pre).
  assert (Hpre : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (pre, mem) current
      (pre, mem) trace).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [tpre Hpre].
  eexists. exact (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity)
    (ST.Virtaddr va) w ai (pre, mem) (translated, mem) current paged
    first second outcome tpre tpage _ Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpage Hread_virtual).
Qed.

(** Connect the exact-board source PMP witness to the virtual-read premise
    consumed by the generic observed FP-load matcher. *)
Theorem scalar_exact_board_fp_aligned_load_pmp_virtual_fault
    h s rom ram fmt va pa ai tlb' translated walk ttrans tfaultpage fault :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  scalar_paging_registers cs eff s ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (pmp_sail_priv eff)) (s, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (s, mem)
    (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt)
        (scalar_fault_address va pa fault), sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros cs priv eff w len mem handle Halign Hranges Htable Htable_translated
    Hhtif Hpaging Hai Hgva Hpmp Hlegal Hrange Hdenied Htranslation Hbus Htranslate Hpage.
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 translated pa len false
    ltac:(lia) ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Hrange Htable_translated) as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated)).
  { rewrite Htable_translated.
    exact (proj1 (scalar_exact_board_pma_tables_agree 0x80000000 ltac:(lia))). }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (bv_unsigned pa + Z.of_nat len <= 0x80000000 + 0x80000000) in Hhi.
    lia. }
  destruct (scalar_ram_read_range_first_pmp_denied_source_auto
    translate_addr_direct cfg cs priv (hart_tlb h) tlb' [] va pa len [] walk
    pma_ram_attrs fault (vb_ram_base board) (vb_ram_size board) ram
    Htranslation Hpma ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    eq_refl Hdenied Hlo Hhi Hnowrap)
    as (reads & prefix_len & Hranges' & Hchunks & Hreads & Hbytes & Hprefix).
  destruct (scalar_load_pmp_range_fault_agrees board cfg translate_addr_direct
    cs priv (hart_tlb h) tlb' translated rom ram va pa fault len pma_ram_attrs walk reads
    ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Htranslation Hpma eq_refl Hdenied Hchunks Hregions Hpmp Hlegal Hvalid Hrange
    Hnowrap Hhtif ltac:(exact Hclint) ltac:(exact Hsig))
    as (tread & _ & Hphysical).
  change (sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
    (translated, mem)
    (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
    (translated, mem) tread) in Hphysical.
  rewrite <- Hai in Htranslate, Hphysical.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault
    (translated, mem) tfaultpage Hpage) as Haddress.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpaging)
    as (tpage & Hpage_pre).
  rewrite <- Hai in Hpage_pre.
  exact (sail_vmem_read_aligned_load_pmp_denied_at board s translated rom ram
    va pa fault (scalar_fault_address va pa fault) w ai
    (translation_active cs eff) tpage ttrans tread tfaultpage
    Halign Hgva Hpage_pre Htranslate Hphysical Haddress).
Qed.
