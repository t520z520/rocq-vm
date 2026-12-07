(** * Exact-PMA full-width policy for odd halfword RAM reads *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailCheckedRamRead ScalarAccessPmaRangeComposition
  ScalarAccessDataPmaAccess ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRam
  MemMisaligned.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_odd_w2_ram_read_policy ram_size s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0 in
  0 < ram_size <= 0x80000000 ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 2 = true ->
  Z.rem (bv_unsigned pa) 2 = 1 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists tpma tcheck,
    sail_run handle
      (Sail.pmaCheck (ST.Physaddr pa) 2 (ST.Load ST.Data) ST.PBMT_PMA false)
      (s, mem) (Values.Ok info) (s, mem) tpma /\
    sail_run handle
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA
        priv (ST.Physaddr pa) 2 false)
      (s, mem) (Values.Ok info) (s, mem) tcheck /\
    Sail.split_misaligned (ST.Physaddr pa) 2 0 ST.CanSplit = ST.returnM (2, 1).
Proof.
  intros board mem handle info Hsize Hram Hodd Htable.
  destruct (scalar_exact_board_ram_data_permissions ram_size s pa W2 false Hsize Hram Htable)
    as (_ & Hallowed & _).
  assert (Hunaligned : Sail.is_aligned_paddr (ST.Physaddr pa) 2 = false).
  { unfold Sail.is_aligned_paddr.
    rewrite SailCheckedRamRead.uint_bv_unsigned64, Hodd. reflexivity. }
  destruct Hallowed as (tpma & Hpma).
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) 2 (ST.Load ST.Data) ST.PBMT_PMA false) s
    (Values.Ok (ST.Build_Phys_Mem_Access_Info
      (if Sail.is_aligned_paddr (ST.Physaddr pa) 2 then ST.CannotSplit else ST.CanSplit) 0))
    s tpma) in Hpma.
  rewrite Hunaligned in Hpma.
  assert (Hphysical : sail_run handle
    (Sail.pmaCheck (ST.Physaddr pa) 2 (ST.Load ST.Data) ST.PBMT_PMA false)
    (s, mem) (Values.Ok info) (s, mem) tpma).
  { now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. }
  exists tpma, (tpma ++ []). split; [exact Hphysical|]. split.
  - unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind; [exact Hphysical|constructor].
  - now apply mem_misaligned_split_misaligned_w2_odd.
Qed.
