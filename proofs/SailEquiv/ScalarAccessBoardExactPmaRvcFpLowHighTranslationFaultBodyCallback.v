(** * Compressed FP load body callback for a RAM/ROM prefix and a high walk fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  PmpEquiv ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection
  ClintEquiv_Profile ScalarAccessBoardControls ScalarAccessSourceBoardMacro Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessSv39PageFault ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

(** This adapter packages the output of the low-range/high-walk theorem in the
    per-entry callback shape consumed by the generic routed RVC FP load proof.
    The source exception and fault address remain explicit throughout. *)
Theorem scalar_exact_board_rvc_fp_low_high_translation_fault_body_callback
    from_rom h sys va pa_low w len second walk_low walk_high tlb1 ic1 tlb_mid exc :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let tlb := tlb1 in
  let fault_va := fst second in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa_low len ->
  scalar_source_single_hart sys ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransFault exc) ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    let post := postfetch in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart post entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      board_mmio_trace board data_txns = [] /\
      board_mmio_trace board data_txns = devices /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_txns
        (LoadFault exc fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb post tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mem) t_read.
Proof.
  intros cs priv eff tlb fault_va rom ram mem ram_bus postfetch
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high
    Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal entry post ai
    Hentry Hcache Hcontrols Hclint Hmhartid.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [lia | lia]).
  destruct Hcontrols as [Hpma Hentry_htif Hukte_entry Hsse_entry Hpbmt_entry].
  assert (Hukte_entry' : pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) entry) =
      MachineWord.N_to_word 1 0) by (intros; exact Hukte_entry).
  destruct (scalar_exact_board_translated_memory_low_high_translation_fault_from_walks
    from_rom post sys entry va pa_low w len second walk_low walk_high tlb_mid exc
    Hmis Hactive Hplan Hsrc_low Hallow_low Hsingle Hsrc_high
    Hram_low Hram_high Hroute_low Hroute_high Hentry Hcache Hpaging Hsatp
    Hpma Hentry_htif Hukte_entry' Hsse_entry Hpbmt_entry Hlegal)
    as (mid & t_low & t_high & t_virtual & reads_low & ctx & fault &
      Htranslate_low & Htranslate_high & Hwalk_trace_low & Hwalk_trace_high &
      Hvirtual & Hload & Hdata_bus & Hdata_mmio & Hmid & Hcache_mid & Hframe_mid &
      Hbits & Haddr & Hgva & Hfault & Hctx).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome true fault ctx fault_va Hwalk_bits Haddr)
    as [Htag _].
  destruct Hctx as [tag Hctx].
  rewrite Hctx in Htag.
  change (tag = scalar_fault_type true (scalar_sv39_is_page_fault fault)) in Htag.
  set (exception := scalar_fault_type true (scalar_sv39_is_page_fault fault)).
  assert (Hkind : scalar_address_exception exc exception).
  { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
  rewrite Hctx, Htag in Hvirtual. fold exception in Hvirtual.
  set (data_txns := (walk_low ++ reads_low) ++ walk_high).
  exists mid, tlb_mid, exception, data_txns, [], t_virtual.
  split; [exact Hdata_mmio|].
  split; [exact Hdata_mmio|].
  split; [exact Hkind|].
  split; [exact Hload|].
  split; [exact Hdata_bus|].
  split.
  - change (R_hart (set_tlb (set_icache (set_tlb h tlb1) ic1) tlb_mid) mid).
    exact Hmid.
  - split; [exact Hcache_mid|].
    split; [exact Hframe_mid|].
    change (sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid,
        scalar_address_exception_context exception fault_va, sail_pc mid)))
      (mid, mem) t_virtual).
    unfold scalar_address_exception_context. exact Hvirtual.
Qed.
