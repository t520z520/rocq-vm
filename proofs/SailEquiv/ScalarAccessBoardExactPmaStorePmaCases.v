(** * Board PMA classification for stores of any positive byte length *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  SailScalarPhysicalBus ScalarAccessAlignedRange.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_store_pma_cases pa len :
  0 < len ->
  pma_check_range cfg pa len AccStore false false = None \/
  (pma_check_range cfg pa len AccStore false false = Some pma_mmio_attrs /\
    (sail_sig_base <= bv_unsigned pa /\ bv_unsigned pa + len <= sail_sig_base + sail_sig_size)) \/
  (pma_check_range cfg pa len AccStore false false = Some pma_mmio_attrs /\
    scalar_clint_window pa len) \/
  (pma_check_range cfg pa len AccStore false false = Some pma_ram_attrs /\
    (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x100000000)).
Proof.
  intros Hlen.
  unfold pma_check_range.
  destruct (paddr_valid pa) eqn:Hvalid; [|now left].
  assert (Hzero : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa len = false).
  { apply bool_decide_false.
    change (~ (0 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0)). lia. }
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size
    vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
    vb_ram_base vb_ram_size app].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs)
    pa len) eqn:Hsig.
  - right; left. split; [reflexivity|].
    unfold pma_region_contains in Hsig. now apply bool_decide_eq_true_1 in Hsig.
  - cbn [lookup_pma].
    destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs)
      pa len) eqn:Hrom.
    + now left.
    + cbn [lookup_pma].
      destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs)
        pa len) eqn:Hclint.
      * right; right; left. split; [reflexivity|]. unfold scalar_clint_window.
        unfold pma_region_contains in Hclint. now apply bool_decide_eq_true_1 in Hclint.
      * cbn [lookup_pma].
        repeat (rewrite Hzero; cbn [lookup_pma]).
        destruct (pma_region_contains
          (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs)
          pa len) eqn:Hram.
        -- right; right; right. split; [reflexivity|].
           unfold pma_region_contains in Hram. now apply bool_decide_eq_true_1 in Hram.
        -- now left.
Qed.
