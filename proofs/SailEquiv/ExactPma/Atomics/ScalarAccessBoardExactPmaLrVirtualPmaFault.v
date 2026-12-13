(** * an exact reserved virtual read reports the translated physical PMA denial *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  PCBridge ClockBridge ScalarAccessPaging ScalarAccessFaultAddress ScalarAccessAlignedLoadPmpRun
  ScalarAccessLrSetup ScalarAccessAtomicVirtualTranslationFault ScalarAccessBoardAtomicGeometry
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaLrVirtualPmpFault ScalarAccessBoardExactPmaLrPmaFault.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_lr_virtual_pma_denied_after_translation
    ram_size cs pre translated rom ram va pa priv aq rl aw ttrans :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  0 < ram_size <= 0x80000000 ->
  scalar_paging_registers cs priv pre ->
  scalar_paging_registers cs priv translated ->
  (translation_active cs priv = false -> pa = va) ->
  is_aligned va w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccLoad true false = None ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv priv))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) access ai aq (aq && rl) true)
    (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros board cfg mem handle w access ai ctx Hsize Hpre Hpost Hbare Halign
    Hpmp Hlegal Hallow Htable Hdeny Htranslate.
  destruct (sail_exact_board_lr_physical_pma_denied ram_size cs translated rom ram pa aw priv aq rl
    Hsize Hpmp Hlegal Hallow Htable Hdeny) as (tread & Hread).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv pre Hpre) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv translated Hpost)
    as (tpage_translated & Hpage_translated).
  assert (Hgva : Sail.access_is_gva ai = false) by (destruct priv; reflexivity).
  assert (Haddress : exists taddr,
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs priv) eqn:Hmode.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tpage_translated Hpage_translated) as Haddr.
      unfold scalar_fault_address in Haddr. rewrite Z.sub_diag, bv_add_Z_0 in Haddr.
      now exists tpage_translated.
    - rewrite <- (Hbare eq_refl).
      exact (sail_bare_aligned_load_fault_address board translated mem ai pa
        tpage_translated Hpage_translated). }
  destruct Haddress as (taddr & Haddress).
  exact (sail_board_lr_virtual_pmp_denied_from_runs board pre translated mem va pa aw aq rl ai
    (translation_active cs priv) tpage ttrans tread taddr Halign Hgva Hpage Htranslate Hread Haddress).
Qed.
