(** * PMA geometry of the concrete Sail Virt board RAM *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.

Open Scope Z_scope.

(** In the concrete Sail board profile, the source PMA list contains several
    peripheral entries (including disabled zero-sized entries) before RAM.
    Every interval wholly inside configured RAM therefore selects the final
    RAM entry. This source-side fact is independent of the Sail PMA table. *)
Theorem scalar_sail_board_ram_pma_lookup ram_size hid (pa : paddr) width :
  0 < ram_size <= 0x80000000 ->
  0 < width ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x80000000 + ram_size ->
  lookup_pma (cfg_regions
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)) pa width =
    Some pma_ram_attrs.
Proof.
  intros Hram Hwidth Hbase Htop.
  unfold board_to_platform_cfg, sail_rva20s64_board_config.
  cbn [cfg_regions vb_sail_profile vb_rom_base vb_rom_size vb_clint_base
    vb_clint_size vb_plic_base vb_plic_size vb_uart_base vb_uart_size
    vb_blk_base vb_blk_size vb_ram_base vb_ram_size vb_sail_profile].
  unfold lookup_pma.
  (* All fixed board apertures end below RAM. *)
  assert (Hsig : pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs) pa width = false).
  { unfold pma_region_contains. apply Bool.not_true_iff_false. intros H.
    apply bool_decide_eq_true in H. destruct H as [_ Hupper].
    cbn [pma_base pma_size] in Hupper.
    unfold sail_sig_base, sail_sig_size in Hupper.
    rewrite Z_to_bv_unsigned in Hupper.
    rewrite bv_wrap_small in Hupper by (change (bv_modulus 64) with (2^64); lia).
    lia. }
  assert (Hrom : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs) pa width = false).
  { unfold pma_region_contains. apply Bool.not_true_iff_false. intros H.
    apply bool_decide_eq_true in H. destruct H as [_ Hupper].
    cbn [pma_base pma_size] in Hupper.
    rewrite Z_to_bv_unsigned in Hupper.
    rewrite bv_wrap_small in Hupper by (change (bv_modulus 64) with (2^64); lia).
    lia. }
  assert (Hclint : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs) pa width = false).
  { unfold pma_region_contains. apply Bool.not_true_iff_false. intros H.
    apply bool_decide_eq_true in H. destruct H as [_ Hupper].
    cbn [pma_base pma_size] in Hupper.
    rewrite Z_to_bv_unsigned in Hupper.
    rewrite bv_wrap_small in Hupper by (change (bv_modulus 64) with (2^64); lia).
    lia. }
  assert (Hplic : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa width = false).
  { unfold pma_region_contains. apply Bool.not_true_iff_false. intros H.
    apply bool_decide_eq_true in H. destruct H as [Hlower Hupper].
    cbn [pma_base pma_size] in Hlower, Hupper.
    rewrite Z_to_bv_unsigned in Hlower, Hupper.
    rewrite bv_wrap_0 in Hlower, Hupper. lia. }
  assert (Huart : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa width = false).
  { unfold pma_region_contains. apply Bool.not_true_iff_false. intros H.
    apply bool_decide_eq_true in H. destruct H as [Hlower Hupper].
    cbn [pma_base pma_size] in Hlower, Hupper.
    rewrite Z_to_bv_unsigned in Hlower, Hupper.
    rewrite bv_wrap_0 in Hlower, Hupper. lia. }
  assert (Hblk : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa width = false).
  { exact Huart. }
  assert (Hramrange : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs) pa width = true).
  { unfold pma_region_contains. apply bool_decide_eq_true. split; [|exact Htop].
    cbn [pma_base pma_size].
    rewrite Z_to_bv_unsigned. rewrite bv_wrap_small
      by (change (bv_modulus 64) with (2^64); lia).
    exact Hbase. }
  cbn [app]. rewrite Hsig, Hrom, Hclint, Hplic, Hramrange. reflexivity.
Qed.

(** A single selected RAM region grants ordinary aligned scalar accesses and
    page-table reads. The width is intentionally kept abstract here; callers
    instantiate it with the architectural access width. *)
Theorem scalar_sail_board_ram_pma_allows ram_size hid (pa : paddr) width :
  0 < ram_size <= 0x80000000 ->
  0 < width ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width <= 0x80000000 + ram_size ->
  paddr_valid pa = true ->
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa width AccLoad false false = Some pma_ram_attrs /\
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa width AccStore false false = Some pma_ram_attrs /\
  pma_check_range
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa width AccLoad false true = Some pma_ram_attrs.
Proof.
  intros Hram Hwidth Hbase Htop Hvalid. repeat split;
    unfold pma_check_range; rewrite Hvalid;
    rewrite scalar_sail_board_ram_pma_lookup by assumption;
    reflexivity.
Qed.
