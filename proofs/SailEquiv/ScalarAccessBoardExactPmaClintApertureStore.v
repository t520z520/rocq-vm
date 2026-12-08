(** * Source and board behavior of a Bare store touching the CLINT aperture *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintApertureAlignedStore
  ScalarAccessBoardExactPmaClintApertureMisalignedStore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_aperture_bare_store pa w (source : word64) cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  exists result txns sys',
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      txns result /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys' /\
    (is_aligned pa w = false -> exists fault, result = StoreFault ExcStoreAccessFault fault [] tlb).
Proof.
  intros Hstart Hend Hbare.
  destruct (is_aligned pa w) eqn:Halign.
  - assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) Hwidth Hstart Hend)
      as [Hwindow | Hedge].
    + destruct (scalar_exact_board_clint_aperture_aligned_store pa w source cs priv tlb sys
        Hwindow Halign Hbare) as (Hsource & Hbus).
      do 3 eexists. split; [exact Hsource|]. split; [exact Hbus|discriminate].
    + pose proof (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) as Hbad.
      congruence.
  - destruct (scalar_exact_board_clint_aperture_misaligned_store_fault pa w source cs priv tlb sys
      Hstart Hend Halign Hbare) as (fault & txns & sys' & Hsource & Hbus).
    exists (StoreFault ExcStoreAccessFault fault [] tlb), txns, sys'.
    split; [exact Hsource|]. split; [exact Hbus|]. now exists fault.
Qed.
