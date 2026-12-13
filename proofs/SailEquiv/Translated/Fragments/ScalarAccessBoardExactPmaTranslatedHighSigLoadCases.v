(** * Classify the translated high SIG version read by fragment length and permission *)
From Stdlib Require Import List ZArith Lia PeanoNat.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_high_sig_load_cases cs eff va w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  (snd second = 4%nat ->
    pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = false) \/
  (w = W8 /\ len = 4%nat /\ snd second = 4%nat /\
    pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true).
Proof.
  intro Hplan.
  destruct (Nat.eq_dec (snd second) 4) as [Hfour | Hshort].
  - destruct (pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad) eqn:Hallow.
    + assert (Hwidth : w = W8 /\ len = 4%nat).
      { destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlen & _ & Hsecond).
        rewrite Hsecond in Hfour. cbn [snd] in Hfour.
        unfold width_bytes_Z in Hlen. clear - Hfour Hlen.
        destruct w; cbn [width_bytes] in Hlen, Hfour.
        - exfalso. lia.
        - exfalso. lia.
        - exfalso. lia.
        - split; [reflexivity|lia]. }
      destruct Hwidth as [Hw Hlen]. right.
      exact (conj Hw (conj Hlen (conj Hfour eq_refl))).
    + left. intros _. reflexivity.
  - left. intro Hfour. contradiction.
Qed.
