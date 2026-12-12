(** * Physical denial on a paged singleton floating-point load *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement HartStateEquiv
  PmpEquiv Sv39EquivPmpScan MemComposition RamChunks ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam ScalarAccessTranslatedRamRead
  ScalarAccessVirtualRamReadSplit ScalarAccessVirtualReadSplitFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTwoFragmentRamLoad ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault
  ScalarAccessSourceRamTrace ScalarAccessReadRangeSuccessTrace.

Import ListNotations.
Open Scope Z_scope.


From RocqVMProofs.SailEquiv Require Import ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaSingleFragmentRamLoadPmpDenial
  ScalarAccessBoardExactPmaSingleFragmentRamLoadPmaDenial ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody FenceEquiv ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect.

Theorem scalar_exact_board_fp_singleton_load_physical_fault_from_walks
    h s rom ram fmt va pa (pmp_fault : option paddr) walk final_tlb :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let width := width_bytes_Z w in
  let target := match pmp_fault with
    | Some fault => scalar_fault_address va pa fault
    | None => va
    end in
  let context := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) ->
  bus_txns_step bus walk ram ram ->
  (match pmp_fault with
   | Some fault =>
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
         pa (width_bytes w) = true /\
       scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
         (width_bytes w) pma_ram_attrs) = Some fault
   | None => pma_check_range cfg pa width AccLoad false false = None
   end) ->
  exists translated reads trace,
    let data := walk ++ reads in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data
      (LoadFault ExcLoadAccessFault target final_tlb) /\
    bus_txns_step bus data ram ram /\
    Forall scalar_ram_load_store_success data /\
    R_hart (set_tlb h final_tlb) translated /\
    R_scalar_direct_translation_cache final_tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros board cfg handle mem bus cs priv tlb eff w width target context ai
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hbounds Hsplit Hactive Hsource Hwalk Hdenial.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hpage_regs.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpage_regs) as [t_page Hpage].
  rewrite Hactive in Hpage.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram
    AccLoad va walk pa final_tlb Hhart Hcache Hpage_regs Sv39PermLoad
    (fun _ => scalar_exact_board_sv39_ukte _ _ Hcontrols)
    (scalar_exact_board_sv39_sse _ _ Hcontrols)
    (scalar_exact_board_sv39_pbmte _ _ Hcontrols)
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize (scalar_exact_board_sv39_pma _ _ Hcontrols))
      (R_hart_pmp _ _ Hhart) Hlegal (scalar_exact_board_sv39_htif _ _ Hcontrols)) Hsource Hwalk)
    as (mid & t_low & Hrun_low & _ & Hmid & Hmid_cache & Hmid_frame).
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid Hmid_frame Hcontrols)
    as Hmid_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h final_tlb) mid eff Hmid Hpaging Hsatp)
    as Hmid_page_regs.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff mid Hmid_page_regs)
    as (t_mid_page & Hmid_page).
  rewrite Hactive in Hmid_page.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  destruct pmp_fault as [fault|].
  - destruct Hdenial as [Hrange Hdenied].
    destruct (scalar_exact_board_single_fragment_load_pmp_denied
      0x80000000 cs priv tlb final_tlb s mid rom ram va pa fault w ai
      walk t_page t_low t_mid_page Hsize Hbounds Hsplit Hactive
      (scalar_exact_board_sv39_pma _ _ Hmid_controls)
      (scalar_exact_board_sv39_htif _ _ Hmid_controls)
      eq_refl Hgva (R_hart_pmp _ _ Hmid) Hlegal Hrange Hdenied
      Hsource Hwalk Hpage Hrun_low Hmid_page)
      as (reads & prefix_len & trace & Hload & Hbus & Hsafe & _ & _ & Hrun).
    exists mid, reads, trace. cbn zeta.
    exact (conj Hload (conj Hbus (conj Hsafe (conj Hmid (conj Hmid_cache (conj Hmid_frame Hrun)))))).
  - destruct (scalar_exact_board_single_fragment_load_pma_denied
      0x80000000 cs priv tlb final_tlb s mid rom ram va pa w ai
      walk t_page t_low t_mid_page Hsize Hbounds Hsplit Hactive
      (scalar_exact_board_sv39_pma _ _ Hmid_controls)
      eq_refl Hgva (R_hart_pmp _ _ Hmid) Hlegal Hdenial
      Hsource Hwalk Hpage Hrun_low Hmid_page)
      as (trace & Hload & Hbus & Hsafe & Hrun).
    exists mid, [], trace. cbn zeta. rewrite app_nil_r.
    exact (conj Hload (conj Hbus (conj Hsafe (conj Hmid (conj Hmid_cache (conj Hmid_frame Hrun)))))).
Qed.
