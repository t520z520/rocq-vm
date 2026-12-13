(** * Replay a paged FP store with a low RAM write and a high protection fault *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFault
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFault.

Theorem scalar_exact_board_fp_split_store_high_protection_fault_from_walks
    h mid_tlb final_tlb s rom ram va pa_low pa_high fmt first (fp_value : word64)
    walk_low walk_high fault_va :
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
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
  ((pma_check_range cfg pa_high second AccStore false false = None /\ fault_va = va_high) \/
   (exists fault,
      sail_physical_byte_range base size pa_high (Z.to_nat second) = true /\
      scalar_first_denied
        (scalar_physical_checks cs eff AccStore pa_high (Z.to_nat second) pma_ram_attrs) = Some fault /\
      fault_va = scalar_fault_address va_high pa_high fault)) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  exists final trace,
    R_hart (set_tlb h final_tlb) final /\
    R_scalar_direct_translation_cache final_tlb final /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final = ST.register_lookup r s) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg final,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc final))) (final, mid_mem) trace.
Proof.
  intros ram_size board cfg handle mem base size bus cs priv tlb eff w data width second va_high len_low
    bytes low_bytes low_buffer mid_ram mid_mem txns ai Hhart Hcache Hpaging Hsatp
    Hlegal Hcontrols Halign Hfirst Hsplit Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hdenied Hwalk_high.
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
  pose proof (scalar_paging_registers_from_hart (set_tlb h mid_tlb) mid eff Hmid Hpaging Hsatp)
    as Hmid_registers.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg (set_tlb h mid_tlb)
    mid rom mid_ram AccStore va_high walk_high pa_high final_tlb Hmid Hmid_cache Hmid_registers
    Sv39PermStore
    (fun _ => scalar_exact_board_sv39_ukte _ _ Hmid_controls)
    (scalar_exact_board_sv39_sse _ _ Hmid_controls) (scalar_exact_board_sv39_pbmte _ _ Hmid_controls)
    (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va_high mid mid_ram
      (scalar_exact_board_pte_pma_regions ram_size 0 mid Hsize (scalar_exact_board_sv39_pma _ _ Hmid_controls))
      (R_hart_pmp _ _ Hmid) Hlegal (scalar_exact_board_sv39_htif _ _ Hmid_controls)) Hhigh Hwalk_high)
    as (final & t_high & Hrun_high & _ & Hfinal & Hfinal_cache & Hframe_high).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size mid final
    Hframe_high Hmid_controls) as Hfinal_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb (set_tlb h mid_tlb) final_tlb)
    final eff Hfinal Hpaging Hsatp) as Hfinal_registers.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hregisters) as (t_page & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mid_mem cs eff final Hfinal_registers)
    as (t_fault_page & Hfault_page).
  rewrite Hactive in Hpage, Hfault_page.
  assert (Hexec : exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg final,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc final))) (final, mid_mem) trace).
  { unfold txns, mid_mem, mid_ram, low_buffer, low_bytes, bytes.
    rewrite <- (scalar_store_payload_agrees w fp_value).
    destruct Hdenied as [[Hpma_denied ->] | (fault & Hrange_high & Hpmp_denied & ->)].
    - exact (scalar_exact_board_two_fragment_store_high_pma_denied ram_size
    cs priv tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high w first ai data
    walk_low walk_high t_page t_low t_high t_fault_page
    Hsize Halign Hfirst Hsplit Hactive eq_refl
    ltac:(unfold Sail.access_is_gva, ai; destruct eff; reflexivity)
    Hpage Hlow Hwalk_low Hrun_low (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls) (R_hart_pmp _ _ Hmid) Hlegal
    Hallow Hrange Hhigh
    ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hwalk_high)
    ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hrun_high)
    (scalar_exact_board_sv39_pma _ _ Hfinal_controls)
    (R_hart_pmp _ _ Hfinal) Hpma_denied
    ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hfault_page)).
    - exact (scalar_exact_board_two_fragment_store_high_pmp_denied ram_size
        cs priv tlb mid_tlb final_tlb s mid final rom ram va pa_low pa_high fault w first ai data
        walk_low walk_high t_page t_low t_high t_fault_page
        Hsize Halign Hfirst Hsplit Hactive eq_refl
        ltac:(unfold Sail.access_is_gva, ai; destruct eff; reflexivity)
        Hpage Hlow Hwalk_low Hrun_low (scalar_exact_board_sv39_pma _ _ Hmid_controls)
        (scalar_exact_board_sv39_htif _ _ Hmid_controls) (R_hart_pmp _ _ Hmid) Hlegal
        Hallow Hrange Hhigh
        ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hwalk_high)
        ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hrun_high)
        (scalar_exact_board_sv39_pma _ _ Hfinal_controls)
        (scalar_exact_board_sv39_htif _ _ Hfinal_controls)
        (R_hart_pmp _ _ Hfinal) Hrange_high Hpmp_denied
        ltac:(unfold data; rewrite scalar_store_payload_agrees; exact Hfault_page)). }
  destruct Hexec as (trace & Hstore & Hdrain & Hbus & Hsafe & Hrun).
  exists final, trace.
  split; [exact Hfinal|]. split; [exact Hfinal_cache|].
  split.
  - intros r Hneq. rewrite (Hframe_high r Hneq). exact (Hframe r Hneq).
  - exact (conj Hstore (conj Hdrain (conj Hbus (conj Hsafe Hrun)))).
Qed.
