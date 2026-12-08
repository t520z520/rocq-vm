(** * Generated narrow split CLINT loads denied by PMP at the first fragment *)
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
  ScalarAccessBoardExactPmaClintSplitWindowPhysical ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintNarrowSplitFirstPmpLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Theorem scalar_exact_board_clint_narrow_split_physical_load_first_pmp_fault
    pa w chunk cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  scalar_clint_window_narrow_split pa w chunk ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa chunk AccLoad = false ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [] (LoadFault ExcLoadAccessFault pa tlb).
Proof.
  intros mem eff Hscope Hbare Hregions Hpmp Hlegal Hdeny.
  pose proof Hscope as (_ & _ & Hrange & Halign & _).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma
    pa w false (pmp_sail_priv eff) s mem Hrange Halign Hregions) as (tpma & Hpma).
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_width_range chunk)
    as Hsize.
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (width_bytes_Z chunk) eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp_run).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z chunk) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa chunk AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hdeny in Hpmp_run.
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_shape
    pa w chunk Hscope) as Hsplit.
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hcount.
  destruct (scalar_clint_window_split_count w chunk) as [|more]; [lia|].
  assert (Hindex : 0 <= 0 < Z.of_nat (Datatypes.S more)) by lia.
  destruct (sail_checked_scalar_ram_read_first_pmp_fault handle
    ltac:(intros T e [regs physical]; reflexivity) (width_bytes_Z w) more (width_bytes_Z chunk)
    (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem) split_info tpma 0
    (ST.E_Load_Access_Fault tt) tpmp (fun _ => Z_to_bv (Z.to_N (8 * width_bytes_Z chunk)) 0)
    Hindex Hpma Hsplit
    ltac:(cbn beta zeta; rewrite Z.mul_0_l,
      ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero; exact Hpmp_run)
    ltac:(intros i Hi; lia)) as (trace & Hchecked).
  cbn beta zeta in Hchecked.
  rewrite Z.mul_0_l, ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hchecked.
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - now apply (scalar_exact_board_clint_narrow_split_source_load_first_pmp_fault pa w chunk).
Qed.
