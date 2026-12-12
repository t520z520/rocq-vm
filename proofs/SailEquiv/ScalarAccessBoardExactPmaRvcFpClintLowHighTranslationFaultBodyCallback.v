(** * Compressed FP load callback for an accepted CLINT low fragment and a high translation fault. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ClockBridge PCBridge
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessDirectTranslationCache ScalarAccessSourceTranslation
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadProjection
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSourceTranslationFault
  ScalarAccessSv39PageFault ScalarAccessTrapHandler Sv39EquivWalkBody ScalarAccessOrdinaryTrapHandler BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

Theorem scalar_exact_board_rvc_fp_clint_low_high_translation_fault_body_callback
    h_read sys va pa_low second walk_low walk_high tlb_mid exc :
  let cs := hart_csr h_read in
  let priv := hart_priv h_read in
  let eff := effective_priv cs priv AccLoad in
  let fault_va := fst second in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let postfetch := h_read in
  let tlb1 := hart_tlb h_read in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransFault exc) ->
  bus_txns_step ram_bus walk_low ram ram ->
  bus_txns_step ram_bus walk_high ram ram ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      (exists value, board_mmio_trace board data_txns =
        [(BusLoad pa_low W4 RData, BusOk value)]) /\
      board_mmio_trace board data_txns = devices /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va W8 data_txns
        (LoadFault exc fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mem) t_read.
Proof.
  intros cs priv eff fault_va ram mem postfetch tlb1
    Hmis Hactive Hplan Hlow Hwidth Hwindow Hnative Hallow Hhigh
    Hram_low Hram_high Hroute_low Hroute_high Hsingle Hpaging Hsatp Hlegal entry ai
    Hentry Hcache Hcontrols Hclint Hmhartid.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Huser : pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) entry) =
      MachineWord.N_to_word 1 0).
  { intros _. exact Hukte. }
  destruct (scalar_exact_board_clint_translated_first_load_high_translation_fault_from_walks
    h_read sys entry va pa_low second walk_low walk_high tlb_mid exc
    Hmis Hactive Hplan Hlow Hwidth Hwindow Hnative Hallow Hhigh Hram_low Hram_high
    Hroute_low Hroute_high Hentry Hcache Hpaging Hsatp Hmhartid Hclint Hpma Hhtif
    Huser Hsse Hpbmt Hlegal)
    as (mid & t_low & t_high & t_read0 & value & ctx & fault &
      _ & _ & _ & _ & Hread & Hload & Hbus & Hmid & Hcache_mid & Hframe &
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
  rewrite Hctx, Htag in Hread. fold exception in Hread.
  set (served := (BusLoad pa_low W4 RData, BusOk value) : BusTxn).
  set (data_txns := walk_low ++ served :: walk_high).
  assert (Hlow_mmio : board_mmio_trace board walk_low = []).
  { exact (scalar_exact_board_data_walk_projects_no_mmio cs priv tlb1 tlb_mid va pa_low
      AccLoad walk_low ram Hlow Hram_low). }
  assert (Hhigh_mmio : board_mmio_trace board walk_high = []).
  { exact (scalar_exact_board_failed_load_walk_projects_no_mmio cs priv tlb_mid fault_va
      walk_high exc ram Hhigh Hram_high). }
  assert (Hprojection : board_mmio_trace board data_txns = [served]).
  { unfold data_txns, served.
    pose proof (scalar_exact_board_clint_split_read_projection [] walk_low walk_high []
      pa_low value eq_refl Hlow_mmio Hhigh_mmio Hwindow) as Hproject.
    now rewrite app_nil_r in Hproject. }
  exists mid, tlb_mid, exception, data_txns, [served], t_read0.
  split; [exists value; exact Hprojection|].
  split; [exact Hprojection|].
  split; [exact Hkind|].
  split; [exact Hload|].
  split; [exact Hbus|].
  split.
  - exact Hmid.
  - split; [exact Hcache_mid|].
    split; [exact Hframe|].
    exact Hread.
Qed.
