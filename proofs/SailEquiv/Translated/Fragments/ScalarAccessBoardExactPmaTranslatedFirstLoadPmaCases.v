(** * Access permissions for the first translated fragment of a page-crossing load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_first_load_pma_cases
    cs priv tlb va w len second walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
  (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs /\
    (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x2000)) \/
  (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_mmio_attrs /\
    scalar_clint_window pa (Z.of_nat len)) \/
  (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs /\
    (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x100000000)).
Proof.
  intros Hplan Htranslate.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    va walk pa tlb' Htranslate) as Hoffset.
  change (bv_unsigned pa mod 4096 = bv_unsigned va mod 4096) in Hoffset.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(reflexivity)) as Hbound.
  unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
  destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w))
    eqn:Hspill; [|discriminate].
  assert (Hlen : Z.to_nat (4096 - bv_unsigned va mod 4096) = len) by congruence.
  assert (Hroom : bv_unsigned pa mod 4096 + Z.of_nat len = 4096).
  { rewrite <- Hlen, Hoffset, Z2Nat.id by lia. lia. }
  assert (Hpositive : 0 < Z.of_nat len).
  { rewrite <- Hlen, Z2Nat.id by lia. lia. }
  unfold pma_check_range.
  destruct (paddr_valid pa) eqn:Hvalid; [|now left].
  assert (Hzero : pma_region_contains
    (mkPMARegion (Z_to_bv 64 0) 0 pma_mmio_attrs) pa (Z.of_nat len) = false).
  { apply bool_decide_false.
    change (~ (0 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0)). lia. }
  cbn [cfg board board_to_platform_cfg sail_rva20s64_board_config cfg_regions lookup_pma
    vb_sail_profile vb_rom_base vb_rom_size vb_clint_base vb_clint_size
    vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
    vb_ram_base vb_ram_size app].
  destruct (pma_region_contains
    (mkPMARegion (Z_to_bv 64 sail_sig_base) sail_sig_size pma_mmio_attrs)
    pa (Z.of_nat len)) eqn:Hsig.
  - exfalso. unfold pma_region_contains in Hsig. apply bool_decide_eq_true_1 in Hsig.
    change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x0C000020) in Hsig.
    pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
    clear - Hsig Hdiv Hroom Hpositive. lia.
  - cbn [lookup_pma].
    destruct (pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x1000) 0x1000 pma_rom_attrs)
      pa (Z.of_nat len)) eqn:Hrom.
    + right; left. split; [reflexivity|].
      unfold pma_region_contains in Hrom. now apply bool_decide_eq_true_1 in Hrom.
    + cbn [lookup_pma].
      destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs)
        pa (Z.of_nat len)) eqn:Hclint.
      * right; right; left. split; [reflexivity|]. unfold scalar_clint_window.
        unfold pma_region_contains in Hclint. now apply bool_decide_eq_true_1 in Hclint.
      * cbn [lookup_pma].
        repeat (rewrite Hzero; cbn [lookup_pma]).
        destruct (pma_region_contains
          (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs)
          pa (Z.of_nat len)) eqn:Hram.
        -- right; right; right. split; [reflexivity|].
           unfold pma_region_contains in Hram. now apply bool_decide_eq_true_1 in Hram.
        -- now left.
Qed.
