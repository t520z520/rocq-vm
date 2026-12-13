(** * Aligned Bare W4 stores to either half of CLINT time and compare *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv IrqEquivTimerProfile ClintEquiv_Profile SailScalarPhysicalBus SailPhysicalBus
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessPaging ScalarAccessPointerMask
  ScalarMstatusModePreservation ScalarAccessExecuteStore ScalarAccessStoreMacro BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardClintWordStoreRoute ClintEquiv_TimerW4Store.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardDeviceWordPayload.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_source_write_clint_timer_word compare high sys (data : word32) : SysState :=
  BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sail_clint_timer_word_store_state compare high (sys_clint sys) data)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Definition scalar_source_clint_timer_word_store_txn compare high (data : word32) : BusTxn :=
  (BusStore (sail_clint_timer_word_store_pa compare high) W4 (zext64 data),
    BusOk (Z_to_bv 64 0)).

Lemma scalar_source_clint_timer_word_store_txn_agrees compare high (value : word64) :
  scalar_source_device_store_txn (sail_clint_timer_word_store_pa compare high) W4 value =
    scalar_source_clint_timer_word_store_txn compare high (scalar_store_payload W4 value).
Proof. apply scalar_source_device_w4_store_txn_agrees. Qed.

Theorem scalar_exact_board_bare_clint_timer_word_virtual_store `{FloatOps}
    sys h s rs1 rs2 (imm : mword 12) (compare high : bool) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let pa := sail_clint_timer_word_store_pa compare high in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let data := scalar_store_payload W4 (read_xreg h rs2) in
  let written := sail_clint_timer_word_store_registers compare high (sys_clint sys) s data in
  let sys_written := scalar_source_write_clint_timer_word compare high sys data in
  let txn := scalar_source_clint_timer_word_store_txn compare high data in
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
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  exists info_trace address_trace write_trace,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai 4)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) 4 data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (written, mem) write_trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys_written /\
    R_clint_hart_zero (sys_clint sys_written) written /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros cs eff ai pa mem data written sys_written txn Hva Hmachine Hhart Hstatus Hpaging HS
    Hpmm Hhartid Hclint Htable Hlegal Hallow.
  assert (Hpma : pma_check_range cfg pa 4 AccStore false false = Some pma_mmio_attrs)
    by (unfold pa; destruct compare, high; reflexivity).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true)
    by (unfold pa; destruct compare, high; reflexivity).
  destruct (scalar_sail_board_clint_timer_word_write_round 0x80000000 sys s compare high data
    Hhartid Hclint) as (twrite & Hwrite & Hroute & Hrelated & Hprojection).
  destruct (scalar_exact_board_bare_device_virtual_store sys h s rs1 rs2 imm pa W4 written
    Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hallow Hpma Halign
    (scalar_sail_board_clint_timer_word_within_mmio_writable board s mem compare high Hhartid)
    (ex_intro _ twrite Hwrite))
    as (tinfo & taddr & tvmem & Hinfo & Haddr & Hvirtual).
  exists tinfo, taddr, tvmem.
  exact (conj Hinfo (conj Haddr (conj Hvirtual (conj Hroute (conj Hrelated Hprojection))))).
Qed.
