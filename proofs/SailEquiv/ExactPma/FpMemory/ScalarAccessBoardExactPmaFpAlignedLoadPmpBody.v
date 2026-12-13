(** * Arbitrary-entry callback for aligned FP loads denied by PMP *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus PmpEquiv Sv39EquivPmpScan HartStateEquiv
  ScalarAccessBoardExactPma ScalarAccessPaging ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpAlignedLoadPhysicalFault
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaFpAlignedLoadPmpWitness
  ScalarAccessBoardExactPmaFpPmpVirtualFault
  PCBridge
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace BoardMmioTrace SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

(* This is the data-entry premise consumed by the generated FP matcher.  The
   denial is explicit; the accompanying ranges and source trace make the
   physical witness usable in the exact-board source route. *)
Definition scalar_exact_board_fp_aligned_load_pmp_entry_route
    (sys : SysState) (h : HartState) (body : ST.regstate) (fmt : FpWidth)
    (va : word64) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let tlb := hart_tlb h in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  exists pa fault tlb' walk translated ttrans tactive tpage reads (prefix_len : nat),
    is_aligned va w = true /\
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] /\
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
      scalar_exact_board_pma_regions 0x80000000 /\
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
      scalar_exact_board_pma_regions 0x80000000 /\
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None /\
    scalar_paging_registers cs eff body /\
    Sail.access_is_gva
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} = false /\
    R_pmp cs translated /\ sv39_pmp_addresses_legal (csr_pmp cs) /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
      (pmp_sail_priv eff)) (body, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    sail_run handle (Sail.is_vmem_active (pmp_sail_priv eff))
      (translated, mem) true (translated, mem) tactive /\
    sail_run handle (Sail.is_vmem_active (pmp_sail_priv eff))
      (body, mem) true (body, mem) tpage /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)]
      (walk ++ reads)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (walk ++ reads) ram ram /\
    (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    board_mmio_trace board (walk ++ reads) = [].

(** Turn the concrete denial route into the two premises used by the observed
    macro replay: a source LoadFault and the matching Sail virtual-load trap. *)
Theorem scalar_exact_board_fp_aligned_load_pmp_entry_fault
    sys h fmt va body :
  scalar_exact_board_fp_aligned_load_pmp_entry_route sys h body fmt va ->
  exists target tlb_data data_trace translated,
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) []
      (hart_tlb h) va (scalar_fp_access_width fmt) data_trace
      (LoadFault ExcLoadAccessFault target tlb_data) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
    board_mmio_trace board data_trace = [] /\
    exists trace, sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va)
        (width_bytes_Z (scalar_fp_access_width fmt)) (ST.Load ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv
             (effective_priv (hart_csr h) (hart_priv h) AccLoad);
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        false false false)
      (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
        scalar_address_exception_context (ST.E_Load_Access_Fault tt) target,
        sail_pc translated)))
      (translated, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace.
Proof.
  intros Hroute.
  destruct Hroute as (pa & fault & tlb' & walk & translated & ttrans & tactive
    & tpage & reads & prefix_len & Halign & Hranges & Htable & Htable_translated
    & Hhtif & Hpaging & Hnogva & Hpmp & Hlegal & Hphysical & Hdenied & Hsource
    & Hbus & Htranslate & Hactive & Hpre & Hranges_reads & Htrace & Hsingle & Hsuccess
    & Hmmio).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (len := width_bytes (scalar_fp_access_width fmt)).
  set (mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
  change (scalar_virtual_ranges
    (translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad)) va
    (scalar_fp_access_width fmt) =
    [(va, width_bytes (scalar_fp_access_width fmt))]) in Hranges.
  assert (Hfragment_route : scalar_exact_board_load_fragment_route cs priv
    (hart_tlb h) va len (walk ++ reads) ExcLoadAccessFault
    (scalar_fault_address va pa fault) tlb' walk).
  { right. exists pa. split; [reflexivity|]. split; [exact Hsource|].
    right. exists fault, reads. repeat split; assumption. }
  pose proof (@scalar_exact_board_fp_aligned_load_physical_fault_source
      h (hart_tlb h) body (sys_ram sys) fmt va (walk ++ reads)
      ExcLoadAccessFault (scalar_fault_address va pa fault) tlb' walk
      Halign Hranges Htable Hfragment_route Hranges_reads Htrace) as Hload.
  assert (Hvirtual : exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va)
      (width_bytes_Z (scalar_fp_access_width fmt)) (ST.Load ST.Data) ai
      false false false)
    (body, mem)
    (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt)
        (scalar_fault_address va pa fault), sail_pc translated)))
    (translated, mem) trace).
  { exact (@scalar_exact_board_fp_aligned_load_pmp_virtual_fault
      h body (sys_rom sys) (sys_ram sys) fmt va pa ai tlb' translated walk
      ttrans tactive fault Halign Hranges Htable Htable_translated Hhtif
      Hpaging eq_refl Hnogva Hpmp Hlegal Hphysical Hdenied Hsource Hbus
      Htranslate Hactive). }
  destruct Hvirtual as [trace Hvirtual].
  exists (scalar_fault_address va pa fault), tlb', (walk ++ reads), translated.
  split; [exact Hload|]. split.
  { pose proof (scalar_sail_board_ram_trace_routes 0x80000000) as Hroute.
    unfold scalar_source_ram_route_agrees in Hroute.
    specialize (Hroute (walk ++ reads) sys (sys_ram sys) Hsingle).
    assert (Hrequests : scalar_ram_macro_requests board (walk ++ reads)).
    { eapply scalar_successful_ram_transactions_routable; eassumption. }
    specialize (Hroute Hrequests Htrace).
    destruct sys; cbn in *; exact Hroute. }
  split; [exact Hmmio|].
  exists trace. exact Hvirtual.
Qed.

