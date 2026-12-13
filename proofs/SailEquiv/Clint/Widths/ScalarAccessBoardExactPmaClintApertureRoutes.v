(** * Access routing for scalar requests that intersect the CLINT aperture *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintWindowWidthCases
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNativeStoreRoute
  ScalarAccessBoardExactPmaClintNativeRouteCases.

Open Scope Z_scope.

Local Definition cfg := board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0.

Theorem scalar_clint_aperture_data_routes pa w acc pmp eff :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  (acc = AccLoad \/ acc = AccStore) ->
  (scalar_clint_aperture_edge_crossing pa (width_bytes_Z w) /\
   is_aligned pa w = false /\ pma_check_range cfg pa (width_bytes_Z w) acc false false = None) \/
  (scalar_clint_window pa (width_bytes_Z w) /\
   pma_check_range cfg pa (width_bytes_Z w) acc false false = Some pma_mmio_attrs /\
   ((is_aligned pa w = true /\
     (pmp_check pmp eff pa w acc = false \/
      (pmp_check pmp eff pa w acc = true /\
       (scalar_clint_native_register_rejected pa w \/ scalar_clint_native_store_route pa w)))) \/
    (exists chunk, scalar_clint_window_narrow_split pa w chunk) \/
    (w = W8 /\ scalar_uniform_width pa 8%nat = W4))).
Proof.
  intros Hstart Hend Hacc.
  destruct (scalar_clint_aperture_intersecting_data_pma pa w acc Hstart Hend Hacc)
    as [[Hwindow Hpma] | [Hedge Hpma]].
  - right. split; [exact Hwindow|]. split; [exact Hpma|].
    destruct (is_aligned pa w) eqn:Halign.
    + left. split; [reflexivity|]. now apply scalar_clint_native_pmp_replay_cases.
    + right.
      destruct (scalar_clint_window_misaligned_split_cases pa w Hwindow Halign)
        as [Hnarrow | [Hw [_ Hchunk]]].
      * now left.
      * now right.
  - left. split; [exact Hedge|]. split; [|exact Hpma].
    now apply scalar_clint_aperture_edge_crossing_unaligned.
Qed.
