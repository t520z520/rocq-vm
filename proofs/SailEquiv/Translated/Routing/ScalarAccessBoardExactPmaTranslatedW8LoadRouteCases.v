(** * Replay premises derived from exact-board W8 load routing *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAnyProtectionFaultBody
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadFaultBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighW8FaultBody
  ScalarAccessBoardExactPmaTranslatedFirstW8LoadRoute
  ScalarAccessBoardExactPmaTranslatedHighW8LoadRoute.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_exact_board_first_w8_load_ok_cases cs eff len pa tlb :
  scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb) ->
  scalar_exact_board_first_w8_load_access_failure cs eff pa len \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa len) \/
  (len = 4%nat /\ scalar_uniform_width pa len = W4 /\
   scalar_clint_window pa 4 /\ ~ scalar_clint_native_register_rejected pa W4 /\
   pmp_check (csr_pmp cs) eff pa W4 AccLoad = true).
Proof.
  intro Hroute. inversion Hroute; subst.
  - now do 2 left.
  - right. right. repeat first [assumption | reflexivity | split].
  - left. right. right. now split.
  - left. right. left. exists true, fault. now split.
  - right. left. exists true. now split.
  - left. right. left. exists false, fault. now split.
  - right. left. exists false. now split.
Qed.

Lemma scalar_exact_board_high_w8_load_ok_cases cs eff len pa tlb :
  scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb) ->
  scalar_exact_board_high_w8_load_access_failure cs eff pa len \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa len /\
   (from_rom = true -> pa = scalar_boot_rom_load_pa)) \/
  (len = 4%nat /\ scalar_clint_window pa 4 /\
   ~ scalar_clint_native_register_rejected pa W4 /\
   pmp_check (csr_pmp cs) eff pa W4 AccLoad = true) \/
  (pa = scalar_sig_version_load_pa /\ len = 4%nat /\
   pmp_check (csr_pmp cs) eff pa W4 AccLoad = true).
Proof.
  intro Hroute. inversion Hroute; subst.
  - now do 2 left.
  - right. right. left. repeat first [assumption | reflexivity | split].
  - left. right. right. left. now split.
  - do 3 right. repeat split; auto.
  - left. do 3 right. now split.
  - left. right. left. exists true, fault. now split.
  - right. left. exists true. split; [now split|easy].
  - left. right. left. exists false, fault. now split.
  - right. left. exists false. split; [now split|discriminate].
Qed.

Lemma scalar_exact_board_high_w8_word_access_fault_route cs priv tlb va second walk pa tlb' :
  let eff := effective_priv cs priv AccLoad in
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk (TransOk pa tlb') ->
  scalar_exact_board_high_w8_load_access_failure cs eff pa (snd second) ->
  scalar_exact_board_translated_high_load_any_protection_denied cs priv pa \/
  (scalar_clint_window pa 4 /\
   pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
   scalar_clint_native_register_rejected pa W4).
Proof.
  intros eff Hplan Hwalk Hfailure.
  destruct (scalar_paged_two_range_split va W8 4%nat second Hplan) as (_ & _ & Hsecond).
  assert (Hfour : snd second = 4%nat) by now rewrite Hsecond.
  pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb priv
    va 4%nat second walk pa tlb' Hplan Hwalk) as Hwidth.
  assert (Hnative : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  rewrite Hfour in Hfailure.
  destruct Hfailure as [Hpma | [(from_rom & denied & Hdenied) |
      [(Hwindow & Hreject) | (_ & Hreject)]]].
  - left. now left.
  - left. right.
    change (pmp_check (csr_pmp cs) eff pa W4 AccLoad = false).
    destruct from_rom; destruct Hdenied as (_ & Hchecks);
      unfold scalar_physical_checks in Hchecks;
      rewrite Hnative, Hwidth in Hchecks;
      change (scalar_first_denied
        [(bv_add_Z pa 0, W4, pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccLoad)] =
        Some denied) in Hchecks;
      rewrite bv_add_Z_0 in Hchecks;
      destruct (pmp_check (csr_pmp cs) eff pa W4 AccLoad);
      [discriminate | reflexivity | discriminate | reflexivity].
  - rewrite Hnative, Hwidth in Hreject.
    destruct (pmp_check (csr_pmp cs) eff pa W4 AccLoad) eqn:Hpmp.
    + right. exact (conj Hwindow (conj eq_refl (Hreject eq_refl))).
    + left. right. exact Hpmp.
  - left. right. exact (Hreject eq_refl).
Qed.
