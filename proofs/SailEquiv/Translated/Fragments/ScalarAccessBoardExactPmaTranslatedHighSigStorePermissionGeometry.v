(** * Permitted fragment lengths at the high-page SIG register *)
From Stdlib Require Import ZArith Lia.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.

Lemma scalar_sig_version_permitted_fragment_sizes cs eff size :
  (0 < size < 8)%nat ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore
    scalar_board_sig_version_write_pa_focused size pma_mmio_attrs) = None ->
  (size = 1%nat \/ size = 2%nat \/ size = 4%nat \/ size = 5%nat \/ size = 7%nat).
Proof.
  intros Hsize Hallow.
  destruct size as [|[|[|[|[|[|[|[|size]]]]]]]]; try (clear - Hsize; lia);
    try (solve [intuition congruence]).
  all: change (Some scalar_board_sig_version_write_pa_focused = None) in Hallow.
  all: discriminate.
Qed.

Lemma scalar_sig_version_permitted_fragment_cases cs eff size :
  (0 < size < 8)%nat ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore
    scalar_board_sig_version_write_pa_focused size pma_mmio_attrs) = None ->
  let chunk := scalar_uniform_width scalar_board_sig_version_write_pa_focused size in
  (size = 4%nat /\ chunk = W4) \/
  (size = 2%nat /\ chunk = W2) \/
  ((size = 1%nat \/ size = 5%nat \/ size = 7%nat) /\ chunk = W1).
Proof.
  intros Hsize Hallow. cbv zeta.
  destruct (scalar_sig_version_permitted_fragment_sizes cs eff size Hsize Hallow)
    as [-> | [-> | [-> | [-> | ->]]]];
    solve [intuition reflexivity].
Qed.
