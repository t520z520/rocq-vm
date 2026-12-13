(** * Run the Bare aligned LOAD phase on a denied protection route *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessBareTranslation ScalarAccessPaging
  ScalarAccessAlignedLoadPmpRun ScalarAccessTranslatedRamRead ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessDataPmaAccess
  ScalarAccessBoardExactPmaAddresses ScalarAccessBoardExactPmaVirtualFault.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_bare_aligned_load_address_protection_denied ram_size cs priv (tlb : TlbState) s rom ram va w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  0 < ram_size <= 0x80000000 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  is_aligned va w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) eff va w AccLoad = false \/
   pma_check_access cfg va w AccLoad false false = None) ->
  exists trace,
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s)))
      (s, mem) trace.
Proof.
  intros board cfg handle mem eff width ai ctx Hsize Hprofile Hbare Halign Hpmp Hlegal Htable Hdenied.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htranslate).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hsource : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb))
    by (apply TransDirect_Bare; exact Hbare).
  destruct (pma_check_access cfg va w AccLoad false false) as [attrs|] eqn:Hpma.
  - assert (Hpmp_denied : pmp_check (csr_pmp cs) eff va w AccLoad = false) by (destruct Hdenied; congruence).
    assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
    destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s false va width
      Hsize Htable Hwidth) as (tpma & Hpma_run).
    assert (Hallowed : scalar_data_pma_allows s false va width).
    { exists tpma.
      change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)
        va width AccLoad false false = Some attrs) in Hpma.
      cbv beta iota zeta in Hpma_run.
      now rewrite Hpma in Hpma_run. }
    destruct (sail_aligned_load_pmp_denied_from_board board rom ram cs s eff va w
      Halign Hallowed Hpmp Hlegal Hpmp_denied) as (tread & Hread).
    rewrite Hbare in Hpage.
    destruct (sail_bare_aligned_load_fault_address board s mem ai va tpage Hpage) as (taddr & Haddr).
    exact (sail_vmem_read_aligned_load_pmp_denied board s s rom ram va va w ai false
      tpage ttrans tread taddr Halign Hgva Hpage Htranslate Hread Haddr).
  - destruct (scalar_exact_pma_virtual_aligned_load_fault ram_size cs priv tlb tlb s s rom ram va va w ai
      [] tpage ttrans tpage Hsize Htable eq_refl Hgva Halign Hsource Hpma Hpage Htranslate Hpage Hpmp Hlegal)
      as (trace & _ & Hfault).
    now exists trace.
Qed.
