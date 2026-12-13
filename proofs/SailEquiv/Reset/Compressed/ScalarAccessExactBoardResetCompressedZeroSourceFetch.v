(** * Source fetch and RAM bus witness for a reset compressed zero halfword *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks SeqMacroOutcome ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetCompressedZeroSource.

Import ListNotations.
Open Scope Z_scope.

(** This is the actual source-side instruction fetch, with its corresponding
    successful RAM bus transaction.  Its only memory assumption is that the
    reset PC contains the zero halfword. *)
Theorem scalar_exact_board_reset_compressed_zero_source_fetch ram :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let h := scalar_board_reset_hart in
  ram_half ram (hart_pc h) = scalar_reset_compressed_zero_half ->
  fetch_instr_direct cfg h
    [ram_read_txn ram RFetch (hart_pc h, W2)]
    (FetchOk 2 (BitOps.zext32 scalar_reset_compressed_zero_half) None
      (hart_tlb h)
      (icache_insert_half (hart_icache h) (hart_pc h)
        scalar_reset_compressed_zero_half)) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    [ram_read_txn ram RFetch (hart_pc h, W2)] ram ram.
Proof.
  intros board cfg h Hzero.
  assert (Halign : bv_bit (hart_pc h) 0 = false) by reflexivity.
  assert (Hbare : translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false)
    by reflexivity.
  assert (Hperm : fetch_permission cfg (hart_csr h) (hart_priv h) (hart_pc h)).
  { split.
    - reflexivity.
    - discriminate. }
  split.
  - replace (@None _) with (decode16 scalar_reset_compressed_zero_half) by reflexivity.
    rewrite <- Hzero.
    change (fetch_instr_using translate_addr_direct cfg h
      [ram_read_txn ram RFetch (hart_pc h, W2)]
      (FetchOk 2 (BitOps.zext32 (ram_half ram (hart_pc h)))
        (decode16 (ram_half ram (hart_pc h))) (hart_tlb h)
        (icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h))))).
    eapply Fetch_Compressed.
    + exact Halign.
    + eapply FetchHalf_BusOk with (txns := []) (pa := hart_pc h).
      * apply TransDirect_Bare. exact Hbare.
      * exact (proj1 Hperm).
      * exact (proj2 Hperm).
    + rewrite Hzero. reflexivity.
  - cbn [ram_read_txn]. econstructor.
    + apply Ram_Load. reflexivity.
    + constructor.
Qed.

Corollary scalar_exact_board_reset_compressed_zero_source_round ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  ram_half ram (hart_pc h) = scalar_reset_compressed_zero_half ->
  exists h' txns,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h ram (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
        (Z_to_bv 64 0)) txns) h' ram /\
    hart_pc h' = Z_to_bv 64 0 /\
    csr_mepc (hart_csr h') = hart_pc h /\
    csr_mcause (hart_csr h') = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
    csr_mtval (hart_csr h') = Z_to_bv 64 0.
Proof.
  intros board cfg sys h Hzero.
  destruct (scalar_exact_board_reset_compressed_zero_source_fetch ram Hzero) as (Hfetch & Hbus).
  pose proof (scalar_exact_board_reset_compressed_zero_source_macro ram disk sectors _
    _ _ Hfetch Hbus) as Hmacro.
  eexists _, _. split; [exact Hmacro |].
  change (hart_pc (apply_trap scalar_board_reset_hart false
    (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) = Z_to_bv 64 0 /\
    csr_mepc (hart_csr (apply_trap scalar_board_reset_hart false
      (exception_code ExcIllegalInstr) (Z_to_bv 64 0))) = hart_pc scalar_board_reset_hart /\
    csr_mcause (hart_csr (apply_trap scalar_board_reset_hart false
      (exception_code ExcIllegalInstr) (Z_to_bv 64 0))) = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
    csr_mtval (hart_csr (apply_trap scalar_board_reset_hart false
      (exception_code ExcIllegalInstr) (Z_to_bv 64 0))) = Z_to_bv 64 0).
  repeat split; apply bv_eq; vm_compute; reflexivity.
Qed.
