(** * Access permissions for a physical read wholly inside boot ROM *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_boot_rom_read_permissions (pa : paddr) len :
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs /\
  paddr_valid pa = true /\
  bv_unsigned pa + Z.of_nat len < bv_modulus 64.
Proof.
  unfold sail_physical_byte_range. intro Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (0x1000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + Z.of_nat len <= 0x2000) in Hhi.
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    clear - Hhi. lia. }
  split; [|split; [exact Hvalid|]].
  - unfold pma_check_range. rewrite Hvalid.
    assert (Hnot_sig : pma_region_contains
      (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs)
      pa (Z.of_nat len) = false).
    { apply bool_decide_false.
      change (~ (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x0C000020)).
      clear - Hhi. lia. }
    assert (Hrom : pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs)
      pa (Z.of_nat len) = true).
    { apply bool_decide_true. exact (conj Hlo Hhi). }
    cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
      vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size
      vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
      vb_ram_base vb_ram_size app].
    rewrite Hnot_sig. cbn [lookup_pma]. now rewrite Hrom.
  - change (bv_unsigned pa + Z.of_nat len < 18446744073709551616).
    clear - Hhi. lia.
Qed.
