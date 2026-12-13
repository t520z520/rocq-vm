(** * Select the first rejected byte or halfword of a misaligned CLINT word load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan BoardMmioTrace
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordOddOffsetLoadFault.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Inductive scalar_clint_word_misalignment :=
| ScalarClintWordPlusTwo
| ScalarClintWordOddOffset (plus_three : bool).

Definition scalar_clint_word_misaligned_addr target offset : paddr :=
  match offset with
  | ScalarClintWordPlusTwo => scalar_clint_word_plus_two_addr target
  | ScalarClintWordOddOffset plus_three => scalar_clint_word_odd_offset_addr target plus_three
  end.

Definition scalar_clint_word_misaligned_chunk_width offset : AccessWidth :=
  match offset with
  | ScalarClintWordPlusTwo => W2
  | ScalarClintWordOddOffset _ => W1
  end.

Definition scalar_clint_word_misaligned_load_txn target offset : BusTxn :=
  (BusLoad (scalar_clint_word_misaligned_addr target offset)
    (scalar_clint_word_misaligned_chunk_width offset) RData, BusFault).

Lemma scalar_clint_word_misaligned_addr_unaligned target offset :
  is_aligned (scalar_clint_word_misaligned_addr target offset) W4 = false.
Proof.
  destruct offset as [|plus_three]; try destruct plus_three.
  all: destruct target as [|compare high]; try (destruct compare, high); reflexivity.
Qed.

Lemma scalar_clint_word_misaligned_load_txn_projects target offset :
  let txn := scalar_clint_word_misaligned_load_txn target offset in
  board_mmio_trace board [txn] = [txn].
Proof.
  destruct offset as [|plus_three]; try destruct plus_three.
  all: destruct target as [|compare high]; try (destruct compare, high); reflexivity.
Qed.

Theorem scalar_exact_board_clint_word_misaligned_load_first_fault target offset cs priv tlb sys s :
  let pa := scalar_clint_word_misaligned_addr target offset in
  let txn := scalar_clint_word_misaligned_load_txn target offset in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa (scalar_clint_word_misaligned_chunk_width offset) AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa W4
      [txn] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys.
Proof.
  destruct offset as [|plus_three].
  - exact (scalar_exact_board_clint_word_plus_two_first_fault target cs priv tlb sys s).
  - exact (scalar_exact_board_clint_word_odd_offset_first_fault target plus_three cs priv tlb sys s).
Qed.
