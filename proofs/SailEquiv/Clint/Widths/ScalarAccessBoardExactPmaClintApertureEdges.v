(** * Exact PMA classification at either CLINT aperture edge *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_clint_aperture_edge_crossing (pa : paddr) (len : Z) : Prop :=
  (bv_unsigned pa < 0x02000000 < bv_unsigned pa + len) \/
  (bv_unsigned pa < 0x020C0000 < bv_unsigned pa + len).

Theorem scalar_clint_aperture_edge_pma_denied pa len acc lrsc ptw :
  0 < len <= 8 ->
  scalar_clint_aperture_edge_crossing pa len ->
  pma_check_range cfg pa len acc lrsc ptw = None.
Proof.
  intros Hlen Hedge.
  unfold scalar_clint_aperture_edge_crossing in Hedge.
  assert (Hnear : 0x01FFFFF8 < bv_unsigned pa < 0x020C0000) by lia.
  assert (Hsig : pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs) pa len = false).
  { apply bool_decide_false.
    change (~ (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x0C000020)).
    lia. }
  assert (Hrom : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa len = false).
  { apply bool_decide_false.
    change (~ (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x2000)).
    lia. }
  assert (Hclint : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs) pa len = false).
  { apply bool_decide_false.
    change (~ (0x02000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x020C0000)).
    lia. }
  assert (Hzero : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa len = false).
  { apply bool_decide_false. change (~ (0 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0)). lia. }
  assert (Hram : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs) pa len = false).
  { apply bool_decide_false.
    change (~ (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x100000000)).
    lia. }
  unfold pma_check_range. destruct (paddr_valid pa); [|reflexivity].
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size
    vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
    vb_ram_base vb_ram_size app].
  rewrite Hsig. cbn [lookup_pma].
  rewrite Hrom. cbn [lookup_pma].
  rewrite Hclint. cbn [lookup_pma].
  rewrite Hzero. cbn [lookup_pma].
  now rewrite Hram.
Qed.

Theorem scalar_clint_aperture_intersection_cases (pa : paddr) len :
  0 < len ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + len ->
  scalar_clint_window pa len \/ scalar_clint_aperture_edge_crossing pa len.
Proof.
  unfold scalar_clint_window, scalar_clint_aperture_edge_crossing. lia.
Qed.

Corollary scalar_clint_aperture_intersecting_data_pma pa w acc :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  (acc = AccLoad \/ acc = AccStore) ->
  (scalar_clint_window pa (width_bytes_Z w) /\
   pma_check_range cfg pa (width_bytes_Z w) acc false false = Some pma_mmio_attrs) \/
  (scalar_clint_aperture_edge_crossing pa (width_bytes_Z w) /\
   pma_check_range cfg pa (width_bytes_Z w) acc false false = None).
Proof.
  intros Hstart Hend Hacc.
  assert (Hlen : 0 < width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) ltac:(lia) Hstart Hend)
    as [Hinside | Hedge].
  - left. split; [exact Hinside|]. apply scalar_clint_window_pma; [lia|exact Hinside|exact Hacc].
  - right. exact (conj Hedge (scalar_clint_aperture_edge_pma_denied pa _ acc false false Hlen Hedge)).
Qed.

Lemma scalar_clint_aperture_edge_crossing_unaligned pa w :
  scalar_clint_aperture_edge_crossing pa (width_bytes_Z w) ->
  is_aligned pa w = false.
Proof.
  intro Hedge.
  unfold is_aligned. apply bool_decide_false. intro Hmod.
  unfold scalar_clint_aperture_edge_crossing in Hedge.
  destruct w; cbv [width_bytes_Z width_bytes] in Hedge, Hmod;
    match type of Hmod with
    | bv_unsigned pa mod ?width = 0 =>
        pose proof (Z.div_mod (bv_unsigned pa) width ltac:(lia)) as Hdiv
    end;
    lia.
Qed.
