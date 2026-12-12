(** * Package an aligned FP PMA denial as a Sail virtual-read fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaLoadFragmentDenial
  ScalarAccessBoardExactPmaFpAlignedLoadPhysicalFault
  ScalarAccessBoardExactPmaFpPmpVirtualFault
  ScalarAccessFpLoadExecution
  ScalarAccessVirtualPmaDenial ScalarAccessFaultAddress
  ScalarAccessOrdinaryTrapHandler SailPostlude PCBridge ScalarAccessPaging
  ScalarAccessAlignedVirtualLoad ScalarAccessVirtualRead
  ScalarAccessReadFaultSubruns PmpEquiv HartStateEquiv Sv39EquivPmpScan.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_pma_checked_read_fault_to_mem_read {S}
    (handle : effect_handler_on S) priv pa width state state' trace :
  sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr pa) width false false false false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state' trace ->
  exists read_trace, sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA priv
      (ST.Physaddr pa) width false false false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state' read_trace.
Proof.
  intro Hchecked. eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hchecked |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - constructor.
Qed.

(** A successful source translation followed by the exact board's denied
    physical load is available to the generic observed-FP-load callback as
    a fault of the virtual read operation.  The returned source relation
    retains the TLB produced by the successful translation. *)
Theorem scalar_exact_board_fp_aligned_load_pma_virtual_fault
    h tlb s rom ram fmt va pa ai tlb' translated walk ttrans tfaultpage :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  scalar_paging_registers cs eff s ->
  is_aligned va w = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (pmp_sail_priv eff)) (s, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
    (LoadFault ExcLoadAccessFault va tlb') /\
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    (s, mem)
    (Values.Err (ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va,
      sail_pc translated))) (translated, mem) trace.
Proof.
  intros cs priv eff w len mem handle Hpaging Haligned Hranges Htable Htable_translated
    Hai Hgva Hpmp Hlegal Hpma Htranslation Hbus Htranslate Hpage.
  destruct (scalar_exact_board_load_fragment_pma_denied 0x80000000 cs priv
    tlb tlb' s translated rom ram va pa len [] ai walk ttrans tfaultpage
    ltac:(lia) ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Htable_translated Hai Hgva Hpmp Hlegal Hpma Htranslation Htranslate Hpage)
    as (canonical_trace & Hsource & Hsafe_source & Hcanonical).
  pose proof (@scalar_exact_board_fp_aligned_load_actual_pma_fault h tlb s rom ram
    fmt va pa ai tlb' translated walk ttrans tfaultpage
    (ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va,
      sail_pc translated)) (translated, mem) canonical_trace
    Haligned Hranges Htable Htable_translated Hai Hgva Hpmp Hlegal Hpma
    Htranslation Hbus Htranslate Hpage Hcanonical) as Hactual.
  destruct Hactual as (Hload & _ & _).
  destruct (sail_exact_board_load_fragment_pma_denied 0x80000000 rom ram cs
    translated eff pa (Z.of_nat len) ltac:(lia)
    ltac:(unfold len; destruct w; cbv [width_bytes]; lia)
    Htable_translated Hpma Hpmp Hlegal)
    as (tchecked & Hchecked).
  destruct (scalar_pma_checked_read_fault_to_mem_read
    handle (pmp_sail_priv eff) pa (Z.of_nat len) (translated, mem) (translated, mem)
    tchecked Hchecked) as (tread & Hread).
  pose proof (sail_scalar_fault_address_paged handle ai va pa pa
    (translated, mem) tfaultpage Hpage) as Haddress.
  unfold scalar_fault_address in Haddress.
  rewrite Z.sub_diag, bv_add_Z_0 in Haddress.
  rewrite <- Hai in Htranslate.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpaging)
    as (tpage & Hpage_pre).
  rewrite <- Hai in Hpage_pre.
  rewrite <- Hai in Hread.
  change (sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA
      (ST.AccessInfo_eff_privilege ai) (ST.Physaddr pa) (width_bytes_Z w)
      false false false)
    (translated, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt))
    (translated, mem) tread) in Hread.
  assert (Hvirtual := @sail_vmem_read_aligned_load_pmp_denied_at
    board s translated rom ram va pa pa va w ai
    (translation_active cs eff) tpage ttrans tread tfaultpage
    Haligned Hgva Hpage_pre Htranslate Hread Haddress).
  split; [exact Hload|].
  destruct Hvirtual as [trace Hvirtual]. exists trace. exact Hvirtual.
Qed.
