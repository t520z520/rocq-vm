(** * Classify an actual translated high read as PMA-denied, device or byte-addressed memory *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedHighLoadRangePmaCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_high_read_range_class
    cs priv tlb va w len second walk pa tlb' :
  let n := snd second in
  let pma := pma_check_range cfg pa (Z.of_nat n) AccLoad false false in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  pma = None \/
  (pma = Some pma_mmio_attrs /\ pa = scalar_sig_version_load_pa) \/
  (pma = Some pma_mmio_attrs /\ scalar_clint_window pa (Z.of_nat n)) \/
  (pma = Some pma_rom_attrs /\
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa n = true) \/
  (pma = Some pma_ram_attrs /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa n = true).
Proof.
  intros n pma Hplan Hwalk.
  destruct (scalar_exact_board_translated_high_load_range_pma_cases
    cs priv tlb va w len second walk pa tlb' Hplan Hwalk)
    as [Hpma|[Hsig|[[Hpma Hrom]|[Hclint|[Hpma Hram]]]]].
  - now left.
  - now right; left.
  - right; right; right; left. split; [exact Hpma|].
    assert (Hlen : (1 <= n <= 7)%nat).
    { unfold n. destruct (scalar_paged_two_range_split va w len second Hplan)
        as (Hfirst & _ & Hsecond).
      rewrite Hsecond. cbn [snd]. unfold width_bytes_Z in Hfirst.
      clear - Hfirst. destruct w; cbn [width_bytes] in *; lia. }
    rewrite Hrom. unfold sail_physical_byte_range. apply bool_decide_true.
    change (0x1000 <= 0x1000 /\ 0x1000 + Z.of_nat n <= 0x2000).
    clear - Hlen. lia.
  - now right; right; left.
  - right; right; right; right. split; [exact Hpma|].
    unfold sail_physical_byte_range. apply bool_decide_true. exact Hram.
Qed.
