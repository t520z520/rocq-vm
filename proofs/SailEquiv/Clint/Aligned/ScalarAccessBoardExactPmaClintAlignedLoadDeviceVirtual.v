(** * Rejected CLINT device transactions on aligned Bare loads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessDataPmaAccess ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessAlignedPmpDenial
  ScalarAccessAlignedLoadPmpRun ScalarAccessBareTranslation ScalarAccessPaging
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessTrapHandler ClockBridge PCBridge
  ScalarAccessGeometry ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedLoadDevicePhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_aligned_wide_load_device_scope (addr : paddr) (w : AccessWidth) : Prop :=
  (w = W4 \/ w = W8) /\
  scalar_clint_window addr (width_bytes_Z w) /\
  Z.rem (bv_unsigned addr) (width_bytes_Z w) = 0 /\
  scalar_clint_native_register_rejected addr w.

Theorem scalar_exact_board_clint_aligned_virtual_load_device_fault pa w cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_fault_context true false pa (Sail.zeros' 5) in
  scalar_clint_aligned_wide_load_device_scope pa w ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr pa) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s)))
      (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_window_load_fault_txn pa w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa w] sys sys.
Proof.
  intros mem eff ai ctx (Hwide & Hrange & Hrem & Hreject) Hhart Hprofile Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_aligned_physical_load_device_fault pa w cs priv tlb sys s
    Hwide Hreject Hrange Hrem Hhart Hbare Hregions Hpmp Hlegal Hallow) as (tread & Hread & Hsource & Hbus).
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
  pose proof (scalar_clint_window_aligned pa w Hrem) as Halign.
  destruct (sail_vmem_read_aligned_load_pmp_denied board s s (sys_rom sys) (sys_ram sys) pa pa w ai
    false tpage ttrans tread taddr Halign Hgva Hpage Htrans Hread Haddr) as (trace & Hvirtual).
  exists trace. exact (conj Hvirtual (conj Hsource Hbus)).
Qed.
