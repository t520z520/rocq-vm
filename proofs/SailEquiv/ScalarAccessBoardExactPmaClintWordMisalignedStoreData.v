(** * Select the data route of a misaligned CLINT word store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan BoardMmioTrace
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPma ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource ScalarAccessBoardExactPmaClintWordPlusTwoStoreFault
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreSource ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_word_misaligned_store_pmp_allowed cs eff pa offset : Prop :=
  match offset with
  | ScalarClintWordPlusTwo =>
      pmp_check (csr_pmp cs) eff pa W2 AccStore = true /\
      pmp_check (csr_pmp cs) eff (bv_add_Z pa 2) W2 AccStore = true
  | ScalarClintWordOddOffset _ =>
      forall i, 0 <= i < 4 -> pmp_check (csr_pmp cs) eff (bv_add_Z pa i) W1 AccStore = true
  end.

Definition scalar_clint_word_misaligned_store_fault_txn target offset (source : word64) : BusTxn :=
  let w := scalar_clint_word_misaligned_chunk_width offset in
  (BusStore (scalar_clint_word_misaligned_addr target offset) w
    (le_bytes_to_word64 (firstn (width_bytes w) (word_to_le_bytes W4 source))), BusFault).

Definition scalar_clint_word_misaligned_store_mmio_fault_txn target offset (source : word64) : BusTxn :=
  let w := scalar_clint_word_misaligned_chunk_width offset in
  (BusStore (scalar_clint_word_misaligned_addr target offset) w
    (mmio_store_word w (le_bytes_to_word64 (firstn (width_bytes w) (word_to_le_bytes W4 source)))), BusFault).

Lemma scalar_clint_word_misaligned_store_fault_txn_projects target offset source :
  board_mmio_trace board [scalar_clint_word_misaligned_store_fault_txn target offset source] =
    [scalar_clint_word_misaligned_store_mmio_fault_txn target offset source].
Proof.
  destruct offset as [|plus_three]; try destruct plus_three.
  all: destruct target as [|compare high]; try (destruct compare, high); reflexivity.
Qed.

Theorem scalar_exact_board_clint_word_misaligned_checked_store_fault target offset (source : word64) cs priv tlb sys s :
  let pa := scalar_clint_word_misaligned_addr target offset in
  let txn := scalar_clint_word_misaligned_store_fault_txn target offset source in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_clint_word_misaligned_store_pmp_allowed cs eff pa offset ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 4 (scalar_store_payload W4 source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4 (word_to_le_bytes W4 source)
      [txn] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  destruct offset as [|plus_three].
  - intros pa txn mem eff ps Hhart Hbare Hregions Hpmp Hlegal (Hlow & Hhigh).
    exact (scalar_exact_board_clint_word_plus_two_checked_store_fault target source cs priv tlb sys s
      Hhart Hbare Hregions Hpmp Hlegal Hlow Hhigh).
  - exact (scalar_exact_board_clint_word_odd_offset_checked_store_fault target plus_three source cs priv tlb sys s).
Qed.
