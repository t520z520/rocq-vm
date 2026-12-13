(** * Generated CLINT W8 faults on the first W4 PMP check *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessReadPmpFault
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPmaClintSplitWindowPhysical ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical
  ScalarAccessBoardExactPmaClintW8FirstPmpSource ScalarAccessBoardExactPmaClintW8SecondPmpStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Local Lemma scalar_clint_w8_word_pmp_denied pa cs eff acc sys s :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 acc = false ->
  exists trace, sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4 (pmp_sail_access acc) (pmp_sail_priv eff))
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    (scalar_pmp_result acc false)
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace.
Proof.
  intros Hpmp Hlegal Hdeny.
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 4 eff acc Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4 (pmp_sail_access acc) (pmp_sail_priv eff))
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    (scalar_pmp_result acc (pmp_check (csr_pmp cs) eff pa W4 acc))
    (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace) in Hrun.
  rewrite Hdeny in Hrun. now exists trace.
Qed.

Theorem scalar_exact_board_clint_w8_physical_load_first_pmp_fault pa cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = false ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 8 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8
      [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros mem eff Hrange Hwidth Hbare Hregions Hpmp Hlegal Hdeny.
  pose proof (ScalarAccessBoardExactPmaClintW8FirstPmpSource.scalar_clint_w8_word_split_unaligned
    pa Hwidth) as Halign.
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 false (pmp_sail_priv eff) s mem Hrange Halign Hregions) as (tpma & Hpma).
  destruct (scalar_clint_w8_word_pmp_denied pa cs eff AccLoad sys s Hpmp Hlegal Hdeny)
    as (tpmp & Hpmp_run).
  pose proof (ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical.scalar_clint_w8_word_split_shape
    pa Hwidth) as Hsplit.
  assert (Hindex : 0 <= 0 < Z.of_nat (Datatypes.S 1)) by lia.
  destruct (sail_checked_scalar_ram_read_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) 8 1 4 (pmp_sail_priv eff) ST.PBMT_PMA
    pa (s, mem) split_info tpma 0 (ST.E_Load_Access_Fault tt) tpmp (fun _ => Z_to_bv 32 0)
    Hindex Hpma Hsplit
    ltac:(cbn beta zeta; rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero;
      exact Hpmp_run) ltac:(intros i Hi; lia)) as (trace & Hchecked).
  cbn beta zeta in Hchecked.
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hchecked.
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - now apply scalar_exact_board_clint_w8_source_load_first_pmp_fault.
Qed.

Theorem scalar_exact_board_clint_w8_physical_store_first_pmp_fault pa source cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  scalar_clint_window pa 8 ->
  scalar_uniform_width pa 8%nat = W4 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = false ->
  exists trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa W8 (word_to_le_bytes W8 source)
      [] (StoreFault ExcStoreAccessFault pa [] tlb).
Proof.
  intros mem eff Hrange Hwidth Hbare Hregions Hpmp Hlegal Hdeny.
  pose proof (ScalarAccessBoardExactPmaClintW8FirstPmpSource.scalar_clint_w8_word_split_unaligned
    pa Hwidth) as Halign.
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa W8 true (pmp_sail_priv eff) s mem Hrange Halign Hregions) as (tpma & Hpma).
  destruct (scalar_clint_w8_word_pmp_denied pa cs eff AccStore sys s Hpmp Hlegal Hdeny)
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
  exists trace. split.
  - exact Hrun.
  - now apply scalar_exact_board_clint_w8_source_store_first_pmp_fault.
Qed.
