(** * Every successful second walk for a translated split load determines its second-range case *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedReadRangeProtectionCases
  ScalarAccessBoardExactPmaTranslatedHighClintLoadCases
  ScalarAccessBoardExactPmaTranslatedHighSigLoadCases.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_split_read_second_cases
    cs priv tlb va w len second walk pa tlb' :
  let n := snd second in
  let eff := effective_priv cs priv AccLoad in
  let chunk := scalar_uniform_width pa n in
  let allowed := negb (scalar_aligned_odd_range pa n) &&
    pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat n) AccLoad false false = None \/
  (exists from_rom fault,
    scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa n fault) \/
  (scalar_clint_window pa (Z.of_nat n) /\
    (allowed = true -> scalar_clint_native_register_rejected pa chunk)) \/
  (pa = scalar_sig_version_load_pa /\
    (n = 4%nat -> pmp_check (csr_pmp cs) eff pa W4 AccLoad = false)) \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa n) \/
  (w = W8 /\ len = 4%nat /\ n = 4%nat /\
    scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
    (pa = scalar_clint_word_address ScalarClintWordMsip0 \/
      pa = scalar_clint_word_address (ScalarClintWordTimerHalf true false))) \/
  (pa = scalar_sig_version_load_pa /\ w = W8 /\ len = 4%nat /\ n = 4%nat /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true).
Proof.
  intros n eff chunk allowed Hplan Hwalk.
  destruct (scalar_exact_board_translated_high_read_range_protection_cases
    cs priv tlb va w len second walk pa tlb' Hplan Hwalk) as
    [Hpma | [Hsig | [Hclint | [from_rom [Hmemory | [fault Hdeny]]]]]].
  - now left.
  - subst pa.
    destruct (scalar_exact_board_translated_high_sig_load_cases cs eff va w len second Hplan)
      as [Hdeny | Haccept].
    + right; right; right; left. exact (conj eq_refl Hdeny).
    + right; right; right; right; right; right. exact (conj eq_refl Haccept).
  - destruct (scalar_exact_board_translated_high_clint_load_cases cfg cs priv tlb va w len
      second walk pa tlb' Hplan Hwalk Hclint) as [Hreject | Haccept].
    + right; right; left. exact (conj Hclint Hreject).
    + right; right; right; right; right; left. exact Haccept.
  - right; right; right; right; left. now exists from_rom.
  - right; left. now exists from_rom, fault.
Qed.
