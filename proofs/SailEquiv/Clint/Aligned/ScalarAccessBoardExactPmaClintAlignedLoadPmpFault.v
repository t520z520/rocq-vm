(** * PMP denials before any CLINT transaction on aligned Bare loads *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessDataPmaAccess ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessAlignedPmpDenial
  ScalarAccessAlignedLoadPmpRun ScalarAccessBareTranslation ScalarAccessPaging
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessTrapHandler ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_aligned_load_window (pa : paddr) (w : AccessWidth) : Prop :=
  is_aligned pa w = true /\ scalar_clint_window pa (width_bytes_Z w).

Local Lemma scalar_clint_window_load_pma_allows pa w s :
  scalar_clint_window pa (width_bytes_Z w) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  scalar_data_pma_allows s false pa (width_bytes_Z w).
Proof.
  intros Hrange Hregions.
  assert (Hsize : 0 < width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa
    (width_bytes_Z w) ltac:(lia) Hregions Hsize) as (trace & Hrun).
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccLoad
    false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|now left]. }
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa (width_bytes_Z w) AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hrun. rewrite Hpma in Hrun.
  now exists trace.
Qed.

Theorem scalar_exact_board_clint_aligned_physical_load_pmp_fault pa w cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  is_aligned pa w = true ->
  scalar_clint_window pa (width_bytes_Z w) ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros mem eff Halign Hrange Hbare Hregions Hpmp Hlegal Hdeny.
  destruct (sail_aligned_load_pmp_denied_from_board board (sys_rom sys) (sys_ram sys) cs s eff pa w
    Halign (scalar_clint_window_load_pma_allows pa w s Hrange Hregions) Hpmp Hlegal Hdeny)
    as (trace & Hrun).
  exists trace. split; [exact Hrun|].
  apply (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb
    pa pa w [] Halign); [now apply TransDirect_Bare|exact Hdeny].
Qed.

Theorem scalar_exact_board_clint_aligned_virtual_load_pmp_fault pa w cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_fault_context true false pa (Sail.zeros' 5) in
  is_aligned pa w = true ->
  scalar_clint_window pa (width_bytes_Z w) ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr pa) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s)))
      (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros mem eff ai ctx Halign Hrange Hprofile Hbare Hregions Hpmp Hlegal Hdeny.
  destruct (scalar_exact_board_clint_aligned_physical_load_pmp_fault pa w cs priv tlb sys s
    Halign Hrange Hbare Hregions Hpmp Hlegal Hdeny) as (tread & Hread & Hsource).
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htrans).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board s mem ai pa pa tpage Hpage)
    as (taddr & Haddr).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (sail_vmem_read_aligned_load_pmp_denied board s s (sys_rom sys) (sys_ram sys) pa pa w ai
    false tpage ttrans tread taddr Halign Hgva Hpage Htrans Hread Haddr) as (trace & Hvirtual).
  exists trace. exact (conj Hvirtual Hsource).
Qed.
