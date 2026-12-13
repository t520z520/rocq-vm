(** * A Bare W8 store to CLINT mtimecmp[0] under the exact PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailIrqUpdate IrqEquivTimerProfile HartStateEquiv ClintEquiv_Profile SailScalarPhysicalBus SailPhysicalBus
  SailScalarPhysicalBusEmbed PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessPmaRangeComposition ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessPaging ScalarAccessPointerMask ScalarMstatusModePreservation ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualWrite ScalarAccessTranslateWrite
  ScalarAccessBoardExactPmaBareDeviceStore ScalarAccessBoardMtimecmpWrite ScalarAccessBoardMtimecmpRoute
  ScalarAccessExecuteStore ScalarAccessAlignedRange MemComposition BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_mtimecmp0_write_pa.

Definition scalar_source_write_mtimecmp0 sys (value : word64) : SysState :=
  let st := sys_clint sys in
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (mkClintState (clint_msip_map st) (<[0%nat := value]> (clint_mtimecmp_map st)) (clint_mtime st))
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Definition scalar_source_mtimecmp0_store_txn (value : word64) : BusTxn :=
  (BusStore pa W8 value, BusOk (Z_to_bv 64 0)).

Theorem scalar_exact_board_source_bare_mtimecmp0_store cs priv tlb (value : word64) :
  let eff := effective_priv cs priv AccStore in
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 value)
    [scalar_source_mtimecmp0_store_txn value] (StoreOk [] tlb).
Proof.
  intros eff Hmachine Hallowed.
  exact (scalar_exact_board_source_bare_device_w8_store cs priv tlb pa value
    Hmachine Hallowed eq_refl eq_refl eq_refl).
Qed.

(** The store updates the concrete CLINT compare register through the
    generated single-fragment virtual path. The source route ends with the
    same compare value, and the Sail physical memory is unchanged. *)
Theorem scalar_exact_board_bare_mtimecmp0_virtual_store `{FloatOps}
    sys h s rs1 rs2 (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let value := read_xreg h rs2 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let written := ST.register_set r_mtimecmp value s in
  let sys_written := scalar_source_write_mtimecmp0 sys value in
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  exists info_trace address_trace write_trace,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (written, mem) write_trace /\
    bus_route_step board (MasterHart 0) (BusStore pa W8 value) sys (BusOk (Z_to_bv 64 0)) sys_written /\
    R_clint_hart_zero (sys_clint sys_written) written /\
    board_mmio_trace board [scalar_source_mtimecmp0_store_txn value] =
      [scalar_source_mtimecmp0_store_txn value].
Proof.
  intros cs eff ai value mem written sys_written Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Hhartid
    Hclint Htable Hlegal Hallow.
  destruct (scalar_sail_board_mtimecmp0_w8_write_round 0x80000000 sys s value Hhartid Hclint)
    as (twrite & Hwrite & Hroute & Hclint' & Hproj).
  destruct (scalar_exact_board_bare_device_w8_virtual_store sys h s rs1 rs2 imm pa written
    Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hallow eq_refl eq_refl
    (scalar_sail_board_mtimecmp0_within_mmio_writable board s mem Hhartid)
    (ex_intro _ twrite Hwrite))
    as (tinfo & taddr & tvmem & Hinfo & Haddr & Hvirtual).
  exists tinfo, taddr, tvmem.
  exact (conj Hinfo (conj Haddr (conj Hvirtual (conj Hroute (conj Hclint' Hproj))))).
Qed.
