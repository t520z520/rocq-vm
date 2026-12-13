(** * Concrete aligned store fault at the exact upper SIG edge, all widths

    This is a narrow specialization of the generic aligned store PMA-denial
    source theorem. The physical address 0x0C000020 is the first byte past
    the SIG aperture; every supported aligned scalar store width is denied
    there by this board's PMA table. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaTranslatedAlignedStorePmaDeniedSource.

Open Scope Z_scope.

Local Definition upper_sig_edge : paddr := Z_to_bv 64 0x0C000020.

Lemma scalar_exact_board_sig_upper_edge_aligned_store_denied w :
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    upper_sig_edge (width_bytes_Z w) AccStore false false = None.
Proof. destruct w; vm_compute; reflexivity. Qed.

Theorem scalar_exact_board_translated_sig_upper_edge_aligned_store_fault_source
    va w (source : word64) cs priv tlb tlb' walk sys :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk
    (TransOk upper_sig_edge tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
    (word_to_le_bytes w source) walk (StoreFault ExcStoreAccessFault va [] tlb') /\
  bus_txns_step (bus_route_step board (MasterHart 0)) walk sys sys /\
  board_mmio_trace board walk = [].
Proof.
  intros board cfg Halign Htranslate Hwalk Hsingle.
  exact (scalar_exact_board_translated_aligned_store_pma_denied_source
    va upper_sig_edge w source cs priv tlb tlb' walk sys
    Halign Htranslate Hwalk Hsingle (scalar_exact_board_sig_upper_edge_aligned_store_denied w)).
Qed.
