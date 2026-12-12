(** * Access permissions for an aligned scalar load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  SailScalarPhysicalBus ScalarAccessAlignedRange.
From RocqVM.ISA Require Import PMP.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_load_pma_cases pa (len : Z) :
  0 < len ->
  pma_check_range cfg pa len AccLoad false false = None \/
  (pma_check_range cfg pa len AccLoad false false = Some pma_mmio_attrs /\
    (sail_sig_base <= bv_unsigned pa /\ bv_unsigned pa + len <= sail_sig_base + sail_sig_size)) \/
  (pma_check_range cfg pa len AccLoad false false = Some pma_rom_attrs /\
    (0x1000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x2000)) \/
  (pma_check_range cfg pa len AccLoad false false = Some pma_mmio_attrs /\
    scalar_clint_window pa len) \/
  (pma_check_range cfg pa len AccLoad false false = Some pma_ram_attrs /\
    (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x100000000)).
Proof.
  intro Hlen.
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
    + right; right; left. split; [reflexivity|].
      unfold pma_region_contains in Hrom. now apply bool_decide_eq_true_1 in Hrom.
    + cbn [lookup_pma].
      destruct (pma_region_contains
        (mkPMARegion (Z_to_bv 64 0x02000000) 0xC0000 pma_mmio_attrs)
        pa len) eqn:Hclint.
      * right; right; right; left. split; [reflexivity|]. unfold scalar_clint_window.
        unfold pma_region_contains in Hclint. now apply bool_decide_eq_true_1 in Hclint.
      * cbn [lookup_pma].
        repeat (rewrite Hzero; cbn [lookup_pma]).
        destruct (pma_region_contains
          (mkPMARegion (Z_to_bv 64 0x80000000) 0x80000000 pma_ram_attrs)
          pa len) eqn:Hram.
        -- right; right; right; right. split; [reflexivity|].
           unfold pma_region_contains in Hram. now apply bool_decide_eq_true_1 in Hram.
        -- now left.
Qed.

Theorem scalar_exact_board_aligned_load_cases cs eff pa w :
  is_aligned pa w = true ->
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None \/
  (exists attrs, pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some attrs /\
    pmp_check (csr_pmp cs) eff pa w AccLoad = false) \/
  (pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
    (range_contains sail_sig_base sail_sig_size pa w = true \/
     scalar_clint_window pa (width_bytes_Z w) \/
     exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa (width_bytes w))).
Proof.
  intro Halign.
  assert (Hlen : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  destruct (scalar_exact_board_load_pma_cases pa (width_bytes_Z w) Hlen)
    as [Hpma | [[Hpma Hsig] | [[Hpma Hrom] | [[Hpma Hclint] | [Hpma Hram]]]]].
  - now left.
  - destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp.
    + right; right. split; [reflexivity|]. left.
      unfold range_contains. apply bool_decide_true. exact Hsig.
    + right; left. now exists pma_mmio_attrs.
  - destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp.
    + right; right. split; [reflexivity|]. right; right. exists true.
      split.
      * change (scalar_first_denied
          (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_rom_attrs) = None).
        rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa
          w pma_rom_attrs Halign), Hpmp. reflexivity.
      * unfold sail_physical_byte_range. apply bool_decide_true. exact Hrom.
    + right; left. now exists pma_rom_attrs.
  - destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp.
    + right; right. split; [reflexivity|]. now right; left.
    + right; left. now exists pma_mmio_attrs.
  - destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp.
    + right; right. split; [reflexivity|]. right; right. exists false.
      split.
      * change (scalar_first_denied
          (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = None).
        rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa
          w pma_ram_attrs Halign), Hpmp. reflexivity.
      * unfold sail_physical_byte_range. apply bool_decide_true. exact Hram.
    + right; left. now exists pma_ram_attrs.
Qed.
