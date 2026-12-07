(** * Exact generated and source semantics for an aligned Bare W8 device store *)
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
  ScalarAccessBareTranslation ScalarAccessVirtualWrite ScalarAccessTranslateWrite ScalarAccessGeometry
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessExecuteStore ScalarAccessAlignedRange MemComposition BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Definition scalar_source_device_w8_store_txn (pa : paddr) (value : word64) : BusTxn :=
  (BusStore pa W8 value, BusOk (Z_to_bv 64 0)).

Lemma scalar_device_store_payload_w8 source : scalar_store_payload W8 source = source.
Proof.
  unfold scalar_store_payload. exact (MemComposition.sail_subrange_full_width W8 source).
Qed.

Lemma scalar_source_device_w8_store_txn_agrees pa value :
  scalar_source_device_store_txn pa W8 value = scalar_source_device_w8_store_txn pa value.
Proof.
  unfold scalar_source_device_store_txn, scalar_source_device_w8_store_txn.
  assert (Hpack : le_bytes_to_word64 (word_to_le_bytes W8 value) = value).
  { unfold le_bytes_to_word64, word_to_le_bytes.
    exact (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 value ltac:(lia) eq_refl). }
  now rewrite Hpack.
Qed.

Theorem scalar_exact_board_source_bare_device_w8_store cs priv tlb pa (value : word64) :
  let eff := effective_priv cs priv AccStore in
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  is_aligned pa W8 = true ->
  split_access_chunks pa W8 = [(pa, W8)] ->
  pma_check_access cfg pa W8 AccStore false false = Some pma_mmio_attrs ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 value)
    [scalar_source_device_w8_store_txn pa value] (StoreOk [] tlb).
Proof.
  intros eff Hmachine Hpmp Halign Hsplit Hpma.
  rewrite <- scalar_source_device_w8_store_txn_agrees.
  exact (scalar_exact_board_source_bare_device_store cs priv tlb pa W8 value
    Hmachine Hpmp Halign Hsplit Hpma).
Qed.

Theorem scalar_exact_board_bare_device_w8_virtual_store `{FloatOps}
    sys h s rs1 rs2 (imm : mword 12) (pa : paddr) written :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let value := read_xreg h rs2 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  pma_check_range cfg pa 8 AccStore false false = Some pma_mmio_attrs ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  (exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    (s, mem) true (s, mem) trace) ->
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) 8 value)
    (s, mem) (Values.Ok true) (written, mem) trace) ->
  exists info_trace address_trace write_trace,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (ST.Store ST.Data) ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr pa) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (written, mem) write_trace.
Proof.
  intros cs eff ai value mem Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hallow
    Hpma Haligned Hwithin Hwrite.
  apply (scalar_exact_board_bare_device_virtual_store sys h s rs1 rs2 imm pa W8 written
    Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Htable Hlegal Hallow Hpma Haligned Hwithin).
  rewrite scalar_device_store_payload_w8. exact Hwrite.
Qed.
