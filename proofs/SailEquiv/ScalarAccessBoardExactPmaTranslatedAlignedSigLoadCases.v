(** * Classify native SIG reads by PMP permission and implemented register *)
From Stdlib Require Import List.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.

Inductive scalar_sig_load_register_case (pa : paddr) (w : AccessWidth) : Prop :=
| ScalarSigVersionLoadCase :
    w = W4 -> pa = scalar_sig_version_load_pa ->
    scalar_sig_load_register_case pa w
| ScalarSigPlatformLoadCase :
    w = W4 -> pa = scalar_sig_platform_load_pa ->
    scalar_sig_load_register_case pa w
| ScalarSigRejectedLoadCase :
    scalar_sig_load_register_rejected pa w ->
    scalar_sig_load_register_case pa w.

Lemma scalar_sig_load_register_cases pa w :
  scalar_sig_load_register_case pa w.
Proof.
  destruct w; try (apply ScalarSigRejectedLoadCase; discriminate).
  destruct (decide (pa = scalar_sig_version_load_pa)) as [Hversion|Hversion].
  - now apply ScalarSigVersionLoadCase.
  - destruct (decide (pa = scalar_sig_platform_load_pa)) as [Hplatform|Hplatform].
    + now apply ScalarSigPlatformLoadCase.
    + apply ScalarSigRejectedLoadCase. intros _. exact (conj Hversion Hplatform).
Qed.

Theorem scalar_exact_board_sig_load_aperture_cases cs priv pa w :
  let allow := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad in
  allow = false \/ (allow = true /\ scalar_sig_load_register_case pa w).
Proof.
  intros allow. destruct allow.
  - right. exact (conj eq_refl (scalar_sig_load_register_cases pa w)).
  - now left.
Qed.
