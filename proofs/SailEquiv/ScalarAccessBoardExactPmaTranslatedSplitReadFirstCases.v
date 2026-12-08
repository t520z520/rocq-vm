(** * Every successful first walk for a translated split load determines its first-range case *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedReadRangeProtectionCases
  ScalarAccessBoardExactPmaTranslatedFirstClintRangeCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_split_read_first_cases
    cs priv tlb va w len second walk pa tlb' :
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa len in
  let allowed := negb (scalar_aligned_odd_range pa len) &&
    pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
  (exists from_rom fault,
    scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa len fault) \/
  (scalar_clint_window pa (Z.of_nat len) /\
    (allowed = true -> scalar_clint_native_register_rejected pa chunk)) \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa len) \/
  (w = W8 /\ len = 4%nat /\ snd second = 4%nat /\
    pa = scalar_clint_word_address (ScalarClintWordTimerHalf false true) /\
    chunk = W4 /\ scalar_clint_window pa 4 /\ Z.rem (bv_unsigned pa) 4 = 0 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true).
Proof.
  intros eff chunk allowed Hplan Hwalk.
  destruct (scalar_exact_board_translated_first_read_range_protection_cases
    cs priv tlb va w len second walk pa tlb' Hplan Hwalk) as
    [Hpma | [Hwindow | [from_rom [Hmemory | [fault Hdeny]]]]].
  - now left.
  - destruct (scalar_exact_board_translated_first_clint_range_cases cfg cs priv tlb va w len
      second walk pa tlb' Hplan Hwalk Hwindow) as [Hreject | Haccept].
    + right; right; left. exact (conj Hwindow Hreject).
    + right; right; right; right. exact Haccept.
  - right; right; right; left. now exists from_rom.
  - right; left. now exists from_rom, fault.
Qed.
