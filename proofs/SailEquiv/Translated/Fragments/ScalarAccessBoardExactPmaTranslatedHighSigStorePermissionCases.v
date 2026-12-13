(** * Exhaustive permission routes for a high-page SIG store *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.

Open Scope Z_scope.

Theorem scalar_sig_version_high_store_permission_cases cs eff size :
  let pa := scalar_board_sig_version_write_pa_focused in
  let check := scalar_first_denied (scalar_physical_checks cs eff AccStore pa size pma_mmio_attrs) in
  (0 < size < 8)%nat ->
  (size = 4%nat /\
    check = if pmp_check (csr_pmp cs) eff pa W4 AccStore then None else Some pa) \/
  (size = 3%nat \/ size = 6%nat) \/
  ((size = 1%nat \/ size = 2%nat) /\ check = Some pa) \/
  ((size = 5%nat \/ size = 7%nat) /\ exists denied, check = Some denied) \/
  ((size = 1%nat \/ size = 2%nat \/ size = 5%nat \/ size = 7%nat) /\ check = None).
Proof.
  intros pa check Hsize.
  destruct size as [|[|[|[|[|[|[|[|size]]]]]]]].
  1: solve [clear -Hsize; lia].
  8: solve [clear -Hsize; lia].
  - assert (Hcheck : check =
      if pmp_check (csr_pmp cs) eff pa W1 AccStore then None else Some pa).
    { change ((if pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W1 AccStore
        then None else Some (bv_add_Z pa 0)) =
        (if pmp_check (csr_pmp cs) eff pa W1 AccStore then None else Some pa)).
      now rewrite bv_add_Z_0. }
    destruct (pmp_check (csr_pmp cs) eff pa W1 AccStore).
    + right; right; right; right. split; [now left|exact Hcheck].
    + right; right; left. split; [now left|exact Hcheck].
  - assert (Hcheck : check =
      if pmp_check (csr_pmp cs) eff pa W2 AccStore then None else Some pa).
    { change ((if pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W2 AccStore
        then None else Some (bv_add_Z pa 0)) =
        (if pmp_check (csr_pmp cs) eff pa W2 AccStore then None else Some pa)).
      now rewrite bv_add_Z_0. }
    destruct (pmp_check (csr_pmp cs) eff pa W2 AccStore).
    + right; right; right; right. split; [right; now left|exact Hcheck].
    + right; right; left. split; [now right|exact Hcheck].
  - right; left. now left.
  - left. split; [reflexivity|].
    change ((if pmp_check (csr_pmp cs) eff (bv_add_Z pa 0) W4 AccStore
      then None else Some (bv_add_Z pa 0)) =
        (if pmp_check (csr_pmp cs) eff pa W4 AccStore then None else Some pa)).
    now rewrite bv_add_Z_0.
  - destruct check as [denied |] eqn:Hcheck.
    + right; right; right; left. split; [now left|now exists denied].
    + right; right; right; right. split; [right; right; now left|reflexivity].
  - right; left. now right.
  - destruct check as [denied |] eqn:Hcheck.
    + right; right; right; left. split; [now right|now exists denied].
    + right; right; right; right. split; [right; right; now right|reflexivity].
Qed.
