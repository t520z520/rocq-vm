(** * Choose exact protection leaves for the two translated scalar read ranges *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedFirstLoadPmaCases
  ScalarAccessBoardExactPmaTranslatedHighReadRangeClass
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_exact_board_two_virtual_read_ranges_are_misaligned va w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  is_aligned va w = false.
Proof.
  intro Hplan. destruct (is_aligned va w) eqn:Halign; [|reflexivity].
  rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate.
Qed.

Lemma scalar_exact_board_translated_memory_range_protection_cases (from_rom : bool) cs eff pa len :
  (if from_rom then sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len
    else sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len) = true ->
  scalar_exact_board_memory_read_range from_rom cs eff pa len \/
  exists fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault.
Proof.
  intro Hrange. unfold scalar_exact_board_memory_read_range, scalar_exact_board_memory_range_pmp_denied.
  destruct from_rom.
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs)) as [fault|].
    + right. exists fault. exact (conj Hrange eq_refl).
    + left. exact (conj eq_refl Hrange).
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs)) as [fault|].
    + right. exists fault. exact (conj Hrange eq_refl).
    + left. exact (conj eq_refl Hrange).
Qed.

Theorem scalar_exact_board_translated_first_read_range_protection_cases
    cs priv tlb va w len second walk pa tlb' :
  let eff := effective_priv cs priv AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
  scalar_clint_window pa (Z.of_nat len) \/
  exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa len \/
    exists fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault.
Proof.
  intros eff Hplan Hwalk.
  destruct (scalar_exact_board_translated_first_load_pma_cases
    cs priv tlb va w len second walk pa tlb' Hplan Hwalk)
    as [Hnone|[[_ Hrom]|[[_ Hclint]|[_ Hram]]]].
  - now left.
  - right; right. exists true.
    apply scalar_exact_board_translated_memory_range_protection_cases.
    unfold sail_physical_byte_range. apply bool_decide_true. exact Hrom.
  - now right; left.
  - right; right. exists false.
    apply scalar_exact_board_translated_memory_range_protection_cases.
    unfold sail_physical_byte_range. apply bool_decide_true. exact Hram.
Qed.

Theorem scalar_exact_board_translated_high_read_range_protection_cases
    cs priv tlb va w len second walk pa tlb' :
  let n := snd second in
  let eff := effective_priv cs priv AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat n) AccLoad false false = None \/
  pa = scalar_sig_version_load_pa \/
  scalar_clint_window pa (Z.of_nat n) \/
  exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa n \/
    exists fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa n fault.
Proof.
  intros n eff Hplan Hwalk.
  destruct (scalar_exact_board_translated_high_read_range_class
    cs priv tlb va w len second walk pa tlb' Hplan Hwalk)
    as [Hnone|[[_ Hsig]|[[_ Hclint]|[[_ Hrom]|[_ Hram]]]]].
  - now left.
  - now right; left.
  - now right; right; left.
  - right; right; right. exists true.
    exact (scalar_exact_board_translated_memory_range_protection_cases true cs eff pa n Hrom).
  - right; right; right. exists false.
    exact (scalar_exact_board_translated_memory_range_protection_cases false cs eff pa n Hram).
Qed.
