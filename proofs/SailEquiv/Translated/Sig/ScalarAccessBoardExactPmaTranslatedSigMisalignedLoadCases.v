(** * Same-page misaligned SIG load routing *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadCases
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedSigSplitFirstRegister.

Theorem scalar_exact_board_sig_misaligned_load_cases cs priv pa w :
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad in
  is_aligned pa w = false ->
  (allow = true -> scalar_sig_load_register_rejected pa chunk) \/
  (w = W8 /\ pa = scalar_sig_platform_load_pa /\ allow = true).
Proof.
  intros chunk allow Halign. destruct allow.
  - destruct (scalar_sig_load_register_cases pa chunk) as
      [Hwidth Hversion | Hwidth Hplatform | Hreject].
    + right.
      destruct (scalar_sig_misaligned_native_load_first_register pa w Halign Hwidth
        (or_introl Hversion)) as [Hw Hpa].
      exact (conj Hw (conj Hpa eq_refl)).
    + right.
      destruct (scalar_sig_misaligned_native_load_first_register pa w Halign Hwidth
        (or_intror Hplatform)) as [Hw Hpa].
      exact (conj Hw (conj Hpa eq_refl)).
    + left. intros _. exact Hreject.
  - left. discriminate.
Qed.
