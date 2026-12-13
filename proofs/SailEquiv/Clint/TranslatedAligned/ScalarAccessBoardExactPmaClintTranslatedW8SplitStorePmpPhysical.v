(** * Generated split CLINT store announcement denied on its second word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan EcallEbreakEquiv
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordStoreRoute ClintEquiv_TimerW4Store ClintEquiv_Profile SailIrqUpdate
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro ScalarAccessBoardExactPmaBareDeviceStore.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintW8SecondPmpStore
  ScalarAccessBoardExactPmaClintW8SecondPmpWindowSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintW8FirstPmpSource
  ScalarAccessBoardExactPmaClintW8FirstPmpPhysical
  ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Theorem scalar_exact_board_clint_translated_w8_physical_store_first_pmp_fault pa cs priv sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem eff Hrange Hwidth Hregions Hpmp Hlegal Hdeny.
  pose proof (ScalarAccessBoardExactPmaClintW8FirstPmpSource.scalar_clint_w8_word_split_unaligned
    pa Hwidth) as Halign.
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 true (pmp_sail_priv eff) s mem Hrange Halign Hregions) as (tpma & Hpma).
  destruct (ScalarAccessBoardExactPmaClintW8FirstPmpPhysical.scalar_clint_w8_word_pmp_denied pa cs eff AccStore sys s Hpmp Hlegal Hdeny)
    as (tpmp & Hpmp_run).
  pose proof (ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical.scalar_clint_w8_word_split_shape
    pa Hwidth) as Hsplit.
  assert (Hindex : 0 <= 0 < Z.of_nat (Datatypes.S 1)) by lia.
  destruct (sail_scalar_mmio_announce_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) 8 1 4 (pmp_sail_priv eff) ST.PBMT_PMA
    pa (s, mem) split_info tpma 0 (ST.E_SAMO_Access_Fault tt) tpmp
    Hindex Hpma Hsplit
    ltac:(cbn beta zeta; rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero;
      exact Hpmp_run) ltac:(intros i Hi; lia)) as (trace & Hrun).
  cbn beta zeta in Hrun.
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hrun.
  now exists trace.
Qed.

Theorem scalar_exact_board_clint_translated_w8_window_store_second_pmp_fault
    (pa : paddr) cs priv sys s :
  let fault := bv_add_Z pa 4 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  scalar_clint_window pa 8 ->
  is_aligned pa W8 = false ->
  scalar_uniform_width pa 8%nat = W4 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros fault mem eff ps Hrange Halign Hwidth Hhart Hregions Hpmp Hlegal Hallow Hafter.
  assert (Hrange0 : scalar_clint_window pa 4)
    by (unfold scalar_clint_window in *; lia).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 true ps s mem Hrange Halign Hregions) as (tpma & Hpriority).
  pose proof (sail_scalar_native_width_agrees pa (width_bytes W8)
    ltac:(cbv [width_bytes]; lia) (scalar_clint_window_split_native pa W8)) as Hsplit.
  change (Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
    ST.returnM (Z.of_nat (8 / width_bytes (scalar_uniform_width pa 8%nat))%nat,
      width_bytes_Z (scalar_uniform_width pa 8%nat))) in Hsplit.
  rewrite Hwidth in Hsplit.
  assert (Hperm : forall addr, exists trace,
    sail_run handle (Sail.pmpCheck (ST.Physaddr addr) 4 (ST.Store ST.Data) ps)
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr W4 AccStore))
    (s, mem) trace).
  { intro addr.
    exact (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr 4 eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)). }
  destruct (Hperm pa) as (tp0 & Hp0). rewrite Hallow in Hp0.
  destruct (Hperm fault) as (tp1 & Hp1). unfold fault in Hp1. rewrite Hafter in Hp1.
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    true pa W4 s mem Hrange0 Hhart) as (tm0 & Hmmio0).
  edestruct (sail_scalar_mmio_announce_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) 8 1 4 ps ST.PBMT_PMA pa (s, mem)
    (ST.Build_Phys_Mem_Access_Info ST.CanSplit 0) tpma
    1 (ST.E_SAMO_Access_Fault tt) tp1)
    as (trace & Hrun).
  - cbn; lia.
  - exact Hpriority.
  - exact Hsplit.
  - cbn beta iota zeta. change (1 * 4) with 4. rewrite sail_scalar_address_offset. exact Hp1.
  - intros i Hi. assert (i = 0) by lia. subst i.
    change (0 * 4) with 0.
    rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    exists tp0, tm0. exact (conj Hp0 Hmmio0).
  - exists trace.
    cbn beta iota zeta in Hrun.
    change (1 * 4) with 4 in Hrun. rewrite sail_scalar_address_offset in Hrun. exact Hrun.
Qed.
