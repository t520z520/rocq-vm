(** * A single translated aligned word store to the SIG version register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessExecuteStore BoardMmioTrace
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessPmaRangeComposition SigEquiv
  ScalarAccessBoardExactPmaClintTranslatedHighSigStoreFragment
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_sig_translated_aligned_word_store_version
    va (source : word64) cs priv sys pre translated ai ttrans tpage :
  let pa := scalar_board_sig_version_write_pa_focused in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let data := scalar_store_payload W4 source in
  let txn := scalar_board_sig_version_store_txn_focused data in
  is_aligned va W4 = true ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) true (pre, mem) tpage ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 data (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (translated, mem) trace /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros pa eff mem data txn Halign Hallow Hpriv Hid Hregions Hpmp Hlegal Htranslate Hpage.
  destruct (sail_sig_version_store_leaves_device_state (sys_sig sys) translated data)
    as (Hdevice & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hphysical.
  set (tdevice := [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.mhartid) None)
    (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated)]
    : list (SI.iEvent (fun _ : Type => ST.exception))).
  destruct (scalar_exact_board_sig_version_checked_store_success source cs priv sys translated
    Hid Hregions Hpmp Hlegal Hallow (ex_intro _ tdevice Hphysical))
    as (tea & tchecked & Hea & Hchecked).
  fold pa mem eff in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
  destruct (scalar_exact_board_clint_translated_aligned_store_success_run
    pre translated translated mem mem va pa W4 source ai true tpage ttrans tea tchecked
    Halign Hpage Htranslate Hea Hchecked) as (trace & Hrun).
  destruct (scalar_sail_board_sig_version_store_route_append_focused 0x80000000 sys [] data
    ltac:(constructor) ltac:(constructor)) as (Hroute & Htrace).
  exists trace. exact (conj Hrun (conj Hroute Htrace)).
Qed.
