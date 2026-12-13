(** * Commit the exact low RAM bytes before a high STORE translation fault *)
From Stdlib Require Import List ZArith Lia Ring.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv
  PmpEquiv Sv39EquivPmpScan ScalarAccessWriteBytes ScalarAccessCheckedRamWrite
  ScalarAccessVirtualWrite ScalarAccessTranslatedRamWrite ScalarAccessVirtualRamStoreSplitFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTwoFragmentRamStoreFault ScalarAccessFpLoadExecution ScalarAccessStoreMacro ScalarAccessExecuteStore.

Theorem scalar_exact_board_fp_two_fragment_store_high_translation_fault
    ram_size cs priv tlb mid_tlb s mid final rom ram va pa_low fmt first ai (fp_value : word64) exc exception
    walk_low walk_high paging_trace translate_low translate_high :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let data := scalar_store_payload w fp_value in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let bytes := word_to_le_bytes w fp_value in
  let low_bytes := firstn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let ctx := scalar_address_exception_context exception va_high in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa_low, ST.PBMT_PMA, tt)) (mid, mem) translate_low ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) mid =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) mid = None ->
  R_pmp cs mid ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range base size pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_address_exception exc exception ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Err (ctx, tt)) (final, mid_mem) translate_high ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault exc va_high [] mid_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va_high /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mid_mem) trace.
Proof.
  cbv zeta.
  rewrite <- scalar_store_payload_agrees.
  apply scalar_exact_board_two_fragment_store_high_translation_fault.
Qed.

From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationContext ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTranslation Sv39EquivWalkBody.

Theorem scalar_exact_board_fp_split_store_high_fault_from_walks
    h mid_tlb s rom ram va pa_low fmt first (fp_value : word64) exc
    walk_low walk_high :
  let ram_size := 0x80000000 in
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let data := scalar_store_payload w fp_value in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let bytes := word_to_le_bytes w fp_value in
  let low_bytes := firstn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls ram_size s ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range base size pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  exists mid exception trace,
    R_hart (set_tlb h mid_tlb) mid /\
    R_scalar_direct_translation_cache mid_tlb mid /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid = ST.register_lookup r s) /\
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault exc va_high [] mid_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid,
        scalar_address_exception_context exception va_high, sail_pc mid))) (mid, mid_mem) trace.
Proof.
  intros ram_size board cfg handle mem base size bus cs priv tlb eff w data width second va_high len_low
    bytes low_bytes low_buffer mid_ram mid_mem txns ai Hhart Hcache Hpaging Hsatp
    Hlegal Hcontrols Halign Hfirst Hsplit Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high.
  assert (Hsize : 0 < ram_size <= 0x80000000) by (unfold ram_size; lia).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hregisters.
  pose proof Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram
    AccStore va walk_low pa_low mid_tlb Hhart Hcache Hregisters Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va s ram
      (scalar_exact_board_pte_pma_regions ram_size 0 s Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hlow Hwalk_low)
    as (mid & t_low & Hrun_low & _ & Hmid & Hmid_cache & Hframe).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s mid
    Hframe Hcontrols) as Hmid_controls.
  destruct (scalar_exact_board_store_translation_fault_context (set_tlb h mid_tlb) mid rom mid_ram
    va_high walk_high exc Hmid Hmid_cache Hmid_controls Hpaging Hsatp Hlegal Hhigh Hwalk_high)
    as (exception & t_high & Hkind & Hrun_high & _).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hregisters) as [t_page Hpage].
  rewrite Hactive in Hpage.
  destruct (scalar_exact_board_fp_two_fragment_store_high_translation_fault
    ram_size cs priv tlb mid_tlb s mid mid rom ram va pa_low fmt first ai fp_value exc exception
    walk_low walk_high t_page t_low t_high Hsize Halign Hfirst Hsplit Hactive eq_refl Hpage Hlow
    Hwalk_low Hrun_low (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls) (R_hart_pmp _ _ Hmid)
    Hlegal Hallow Hrange Hhigh Hwalk_high Hkind Hrun_high)
    as (trace & Hstore & Hdrain & Hbus & Hsafe & _ & Hrun).
  exists mid, exception, trace.
  exact (conj Hmid (conj Hmid_cache (conj Hframe (conj Hkind
    (conj Hstore (conj Hdrain (conj Hbus (conj Hsafe Hrun)))))))).
Qed.
