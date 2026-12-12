(** * A physical access fault on the first fragment of a misaligned floating-point store *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationContext ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTranslation Sv39EquivWalkBody.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaMisalignedRamStorePmpDenial
  ScalarAccessBoardExactPmaStoreFragmentDenial.

Theorem scalar_exact_board_fp_misaligned_store_first_physical_fault_from_walks
    h final_tlb s rom ram va pa (pmp_fault : option paddr) fmt first (fp_value : word64)
    walk :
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
  let paged := translation_active cs eff in
  let target := match pmp_fault with
    | Some fault => scalar_fault_address va pa fault
    | None => va
    end in
  let bytes := word_to_le_bytes w fp_value in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls ram_size s ->
  is_aligned va w = false ->
  ((paged = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)) \/
   (first = width /\ scalar_virtual_ranges paged va w = [(va, width_bytes w)])) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
  bus_txns_step bus walk ram ram ->
  (match pmp_fault with
   | Some fault =>
       sail_physical_byte_range base size pa (Z.to_nat first) = true /\
       scalar_first_denied
         (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault
   | None => pma_check_range cfg pa first AccStore false false = None
   end) ->
  exists final trace,
    R_hart (set_tlb h final_tlb) final /\
    R_scalar_direct_translation_cache final_tlb final /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final = ST.register_lookup r s) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] final_tlb) /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg final,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target, sail_pc final))) (final, mem) trace.
Proof.
  intros ram_size board cfg handle mem base size bus cs priv tlb eff w data width paged target bytes ai
    Hhart Hcache Hpaging Hsatp Hlegal Hcontrols Halign Hplan Hwalk Hserved Hdenied.
  assert (Hsize : 0 < ram_size <= 0x80000000) by (unfold ram_size; lia).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hregisters.
  pose proof Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram
    AccStore va walk pa final_tlb Hhart Hcache Hregisters Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va s ram
      (scalar_exact_board_pte_pma_regions ram_size 0 s Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Hwalk Hserved)
    as (mid & t_low & Hrun_low & _ & Hmid & Hmid_cache & Hframe).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s mid
    Hframe Hcontrols) as Hmid_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h final_tlb) mid eff Hmid Hpaging Hsatp)
    as Hmid_registers.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hregisters) as [t_page Hpage].
  destruct (sail_scalar_is_vmem_active_board board mem cs eff mid Hmid_registers)
    as [t_fault_page Hfault_page].
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  destruct pmp_fault as [fault|].
  - destruct Hdenied as [Hrange Hdeny].
    pose proof (scalar_exact_board_misaligned_store_initial_pmp_denied
      ram_size cs priv tlb final_tlb s mid rom ram va pa fault w first ai
      data walk t_page t_low t_fault_page) as Hphysical.
    cbv zeta in Hphysical. unfold data in Hphysical.
    rewrite (scalar_store_payload_agrees w fp_value) in Hphysical.
    destruct (Hphysical Hsize Halign Hplan (scalar_exact_board_sv39_pma _ _ Hmid_controls)
      (scalar_exact_board_sv39_htif _ _ Hmid_controls) eq_refl Hgva (R_hart_pmp _ _ Hmid)
      Hlegal Hrange Hdeny Hwalk Hserved Hpage Hrun_low Hfault_page)
      as (trace & Hstore & Hbus & Hsafe & Hrun).
    exists mid, trace.
    exact (conj Hmid (conj Hmid_cache (conj Hframe (conj Hstore (conj Hbus (conj Hsafe Hrun)))))).
  - pose proof (scalar_exact_board_misaligned_store_initial_pma_denied
      ram_size cs priv tlb final_tlb s mid rom ram va pa w first ai
      data walk t_page t_low t_fault_page) as Hphysical.
    cbv zeta in Hphysical. unfold data in Hphysical.
    rewrite (scalar_store_payload_agrees w fp_value) in Hphysical.
    destruct (Hphysical Hsize Halign Hplan (scalar_exact_board_sv39_pma _ _ Hmid_controls)
      eq_refl Hgva (R_hart_pmp _ _ Hmid) Hlegal Hdenied Hwalk Hserved Hpage Hrun_low Hfault_page)
      as (trace & Hstore & Hbus & Hsafe & Hrun).
    exists mid, trace.
    exact (conj Hmid (conj Hmid_cache (conj Hframe (conj Hstore (conj Hbus (conj Hsafe Hrun)))))).
Qed.
