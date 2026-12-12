(** * A high physical access fault after a served low floating-point load fragment *)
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
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFault
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFault ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody FenceEquiv ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect.

Theorem scalar_exact_board_fp_split_load_high_physical_fault_from_walks
    h s rom ram fmt va pa_low pa_high (pmp_fault : option paddr) first walk_low walk_high mid_tlb final_tlb :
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
  let va_high := @add_vec_int 64 va first in
  let target := match pmp_fault with
    | Some fault => scalar_fault_address va_high pa_high fault
    | None => va_high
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
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_high ram ram ->
  (match pmp_fault with
   | Some fault =>
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
         pa_high (Z.to_nat (width - first)) = true /\
       scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high
         (Z.to_nat (width - first)) pma_ram_attrs) = Some fault
   | None => pma_check_range cfg pa_high (width - first) AccLoad false false = None
   end) ->
  exists high reads_low reads_high trace,
    let data := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data
      (LoadFault ExcLoadAccessFault target final_tlb) /\
    bus_txns_step bus data ram ram /\
    Forall scalar_ram_load_store_success data /\
    R_hart (set_tlb h final_tlb) high /\
    R_scalar_direct_translation_cache final_tlb high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, context, sail_pc high)))
      (high, mem) trace.
Proof.
  intros board cfg handle mem bus cs priv tlb eff w width va_high target context ai
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hbounds Hsplit Hactive Hsource_low Hwalk_low
    Hallow_low Hrange_low Hsource_high Hwalk_high Hdenial.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hpage_regs.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpage_regs) as [t_page Hpage].
  rewrite Hactive in Hpage.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram
    AccLoad va walk_low pa_low mid_tlb Hhart Hcache Hpage_regs Sv39PermLoad
    (fun _ => scalar_exact_board_sv39_ukte _ _ Hcontrols)
    (scalar_exact_board_sv39_sse _ _ Hcontrols)
    (scalar_exact_board_sv39_pbmte _ _ Hcontrols)
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize (scalar_exact_board_sv39_pma _ _ Hcontrols))
      (R_hart_pmp _ _ Hhart) Hlegal (scalar_exact_board_sv39_htif _ _ Hcontrols)) Hsource_low Hwalk_low)
    as (mid & t_low & Hrun_low & _ & Hmid & Hmid_cache & Hmid_frame).
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid Hmid_frame Hcontrols)
    as Hmid_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h mid_tlb) mid eff Hmid Hpaging Hsatp) as Hmid_page_regs.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg (set_tlb h mid_tlb) mid rom ram
    AccLoad va_high walk_high pa_high final_tlb Hmid Hmid_cache Hmid_page_regs Sv39PermLoad
    (fun _ => scalar_exact_board_sv39_ukte _ _ Hmid_controls)
    (scalar_exact_board_sv39_sse _ _ Hmid_controls)
    (scalar_exact_board_sv39_pbmte _ _ Hmid_controls)
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_high mid ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize (scalar_exact_board_sv39_pma _ _ Hmid_controls))
      (R_hart_pmp _ _ Hmid) Hlegal (scalar_exact_board_sv39_htif _ _ Hmid_controls)) Hsource_high Hwalk_high)
    as (high & t_high & Hrun_high & _ & Hhigh & Hhigh_cache & Hhigh_frame).
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 mid high Hhigh_frame Hmid_controls)
    as Hhigh_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h final_tlb) high eff Hhigh Hpaging Hsatp) as Hhigh_page_regs.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff high Hhigh_page_regs)
    as (t_high_page & Hhigh_page).
  rewrite Hactive in Hhigh_page.
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  destruct pmp_fault as [fault|].
  - destruct Hdenial as [Hrange_high Hdeny_high].
    destruct (scalar_exact_board_two_fragment_load_high_pmp_denied
    0x80000000 cs priv tlb mid_tlb final_tlb s mid high rom ram va pa_low pa_high fault w first ai
    walk_low walk_high t_page t_low t_high t_high_page Hsize Hbounds Hsplit Hactive
    eq_refl Hgva Hpage Hsource_low Hwalk_low Hrun_low
    (scalar_exact_board_sv39_pma _ _ Hmid_controls) (scalar_exact_board_sv39_htif _ _ Hmid_controls)
    (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hrange_low Hsource_high Hwalk_high Hrun_high
    (scalar_exact_board_sv39_pma _ _ Hhigh_controls) (scalar_exact_board_sv39_htif _ _ Hhigh_controls)
    (R_hart_pmp _ _ Hhigh) Hrange_high Hdeny_high Hhigh_page)
    as (reads_low & reads_high & prefix_len & trace & _ & Hsource & Hbus & Hsafe & _ & _ & _ & Hrun).
    exists high, reads_low, reads_high, trace. cbn zeta.
    split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hsafe|].
    split; [exact Hhigh|]. split; [exact Hhigh_cache|]. split; [|exact Hrun].
    intros r Hreg. now rewrite Hhigh_frame, Hmid_frame.
  - destruct (scalar_exact_board_two_fragment_load_high_pma_denied
      0x80000000 cs priv tlb mid_tlb final_tlb s mid high rom ram va pa_low pa_high w first ai
      walk_low walk_high t_page t_low t_high t_high_page Hsize Hbounds Hsplit Hactive
      eq_refl Hgva Hpage Hsource_low Hwalk_low Hrun_low
      (scalar_exact_board_sv39_pma _ _ Hmid_controls) (scalar_exact_board_sv39_htif _ _ Hmid_controls)
      (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hrange_low Hsource_high Hwalk_high Hrun_high
      (scalar_exact_board_sv39_pma _ _ Hhigh_controls) (R_hart_pmp _ _ Hhigh) Hdenial Hhigh_page)
      as (reads_low & trace & _ & Hsource & Hbus & Hsafe & _ & Hrun).
    exists high, reads_low, [], trace. cbn zeta.
    rewrite app_nil_r.
    split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hsafe|].
    split; [exact Hhigh|]. split; [exact Hhigh_cache|]. split; [|exact Hrun].
    intros r Hreg. now rewrite Hhigh_frame, Hmid_frame.
Qed.

Theorem scalar_exact_board_fp_split_load_high_pmp_fault_from_walks
    h s rom ram fmt va pa_low pa_high fault first walk_low walk_high mid_tlb final_tlb :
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
  let va_high := @add_vec_int 64 va first in
  let target := scalar_fault_address va_high pa_high fault in
  let context := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_high ram ram ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high (Z.to_nat (width - first)) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_high (Z.to_nat (width - first)) pma_ram_attrs) = Some fault ->
  exists high reads_low reads_high trace,
    let data := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data
      (LoadFault ExcLoadAccessFault target final_tlb) /\
    bus_txns_step bus data ram ram /\
    Forall scalar_ram_load_store_success data /\
    R_hart (set_tlb h final_tlb) high /\
    R_scalar_direct_translation_cache final_tlb high /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r s) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, context, sail_pc high)))
      (high, mem) trace.
Proof.
  cbn zeta.
  intros Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hbounds Hsplit Hpaged
    Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high Hrange_high Hdenied.
  exact (scalar_exact_board_fp_split_load_high_physical_fault_from_walks
    h s rom ram fmt va pa_low pa_high (Some fault) first walk_low walk_high mid_tlb final_tlb
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hbounds Hsplit Hpaged
    Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high (conj Hrange_high Hdenied)).
Qed.
