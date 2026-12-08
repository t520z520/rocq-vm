(** * Size and permission cases for a translated high-page SIG store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigStorePermissionGeometry
  ScalarAccessBoardExactPmaTranslatedHighSigStoreCases
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.
Import ListNotations.
Open Scope Z_scope.

Definition scalar_sig_version_store_range_admission size (decision : option paddr) : Prop :=
  let base := scalar_board_sig_version_write_pa_focused in
  (size = 4%nat /\ decision = None) \/
  (size = 4%nat /\ decision = Some base) \/
  ((size = 1%nat \/ size = 2%nat \/ size = 5%nat \/ size = 7%nat) /\ decision = None) \/
  ((size = 3%nat \/ size = 6%nat) /\ decision = Some base) \/
  ((size = 1%nat \/ size = 2%nat) /\ decision = Some base) \/
  ((size = 5%nat \/ size = 7%nat) /\ exists fault, decision = Some fault).

Lemma scalar_sig_version_store_range_cases cs eff size :
  let base := scalar_board_sig_version_write_pa_focused in
  let decision := scalar_first_denied
    (scalar_physical_checks cs eff AccStore base size pma_mmio_attrs) in
  (0 < size < 8)%nat ->
  scalar_sig_version_store_range_admission size decision.
Proof.
  intros base decision Hsize. unfold scalar_sig_version_store_range_admission. cbv zeta.
  destruct (Nat.eq_dec size 4%nat) as [-> | Hword].
  { unfold decision, base.
    replace (scalar_first_denied (scalar_physical_checks cs eff AccStore
      scalar_board_sig_version_write_pa_focused 4%nat pma_mmio_attrs)) with
      (if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore
        then None else Some scalar_board_sig_version_write_pa_focused) by reflexivity.
    destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W4 AccStore);
      intuition reflexivity. }
  destruct decision as [fault |] eqn:Hdecision.
  - assert (Hcases : (size = 3%nat \/ size = 6%nat) \/
      (size = 1%nat \/ size = 2%nat) \/ (size = 5%nat \/ size = 7%nat)) by lia.
    destruct Hcases as [Hodd | [Hnative | Hsplit]].
    + right; right; right; left. split; [exact Hodd|].
      unfold decision, base in Hdecision.
      destruct Hodd as [-> | ->]; symmetry; exact Hdecision.
    + right; right; right; right; left. split; [exact Hnative|].
      unfold decision, base in Hdecision.
      destruct Hnative as [-> | ->].
      * change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W1 AccStore
          then None else Some scalar_board_sig_version_write_pa_focused) = Some fault) in Hdecision.
        destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W1 AccStore);
          congruence.
      * change ((if pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W2 AccStore
          then None else Some scalar_board_sig_version_write_pa_focused) = Some fault) in Hdecision.
        destruct (pmp_check (csr_pmp cs) eff scalar_board_sig_version_write_pa_focused W2 AccStore);
          congruence.
    + right; right; right; right; right. split; [exact Hsplit|now exists fault].
  - assert (Hnone : scalar_first_denied
        (scalar_physical_checks cs eff AccStore scalar_board_sig_version_write_pa_focused size
          pma_mmio_attrs) = None) by exact Hdecision.
    pose proof (scalar_sig_version_permitted_fragment_sizes cs eff size Hsize Hnone) as Hallowed.
    right; right; left. split; [lia | reflexivity].
Qed.


Lemma scalar_sig_version_store_second_range_cases cs eff (va : vaddr) len second :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  scalar_sig_version_store_range_admission (snd second)
    (scalar_first_denied (scalar_physical_checks cs eff AccStore
      scalar_board_sig_version_write_pa_focused (snd second) pma_mmio_attrs)).
Proof.
  intro Hplan.
  apply scalar_sig_version_store_range_cases.
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & _ & Hsecond).
  change (0 < Z.of_nat len < 8) in Hfirst.
  rewrite Hsecond. change (0 < 8 - len < 8)%nat.
  clear - Hfirst. lia.
Qed.

Lemma scalar_exact_board_translated_high_sig_store_dispatch cfg cs tlb priv va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk (TransOk pa tlb') ->
  sail_sig_base <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat (snd second) <= sail_sig_base + sail_sig_size ->
  pa = scalar_board_sig_version_write_pa_focused /\
  scalar_sig_version_store_range_admission (snd second)
    (scalar_first_denied (scalar_physical_checks cs (effective_priv cs priv AccStore)
      AccStore pa (snd second) pma_mmio_attrs)).
Proof.
  intros Hplan Hwalk Hlo Hhi.
  assert (Hsize : 0 < Z.of_nat (snd second)).
  { destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & _ & Hsecond).
    change (0 < Z.of_nat len < 8) in Hfirst.
    rewrite Hsecond. change (0 < Z.of_nat (8 - len)).
    clear - Hfirst. lia. }
  assert (Haddr : pa = scalar_board_sig_version_write_pa_focused).
  { exact (scalar_exact_board_translated_high_sig_address_any_size cfg cs tlb priv
      AccStore va W8 len second walk pa tlb' (Z.of_nat (snd second))
      Hplan Hwalk Hsize Hlo Hhi). }
  split; [exact Haddr|].
  rewrite Haddr. exact (scalar_sig_version_store_second_range_cases cs
    (effective_priv cs priv AccStore) va len second Hplan).
Qed.
