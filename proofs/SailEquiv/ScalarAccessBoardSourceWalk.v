(** * Relating concrete board PTE reads in a successful source walk *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  ScalarAccessBootPma ScalarAccessBoardPteRead ScalarAccessSourceWalk
  Sv39EquivPteRead Sv39EquivWalkBody Sv39EquivPmpScan.

Open Scope Z_scope.

Theorem scalar_sail_board_ram_pte_reads_paired ram_size hid cs va s ram :
  let board := sail_rva20s64_board_config ram_size in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  scalar_ram_pte_reads_paired (board_to_platform_cfg board hid)
    cs (vb_ram_base board) (vb_ram_size board) va s ram.
Proof.
  intros board Hsize Hpmp Hlegal Htable Hhtif level table pte pa Hallow _ Hram.
  inversion Hram as [addr width kind before Hrange| | |]; subst.
  pose proof (scalar_sail_board_paired_pte_read ram_size hid cs (vb_ram_base board)
    va s ram level table Hsize eq_refl Hrange Hallow Hpmp Hlegal Htable Hhtif) as Hread.
  rewrite pte_read_payload_eq_le in Hread. exact Hread.
Qed.
