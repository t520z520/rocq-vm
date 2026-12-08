(** * The first PMP decision for a source MMIO fragment *)
From Stdlib Require Import List ZArith Bool Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_mmio_first_check_decision cs eff acc pa len chunk allowed rest :
  scalar_physical_checks cs eff acc pa len pma_mmio_attrs =
    (pa, chunk, allowed) :: rest ->
  chunk = scalar_uniform_width pa len /\
  allowed = (negb (scalar_aligned_odd_range pa len) &&
    pmp_check (csr_pmp cs) eff pa chunk acc).
Proof.
  intro Hhead.
  unfold scalar_physical_checks in Hhead. cbv beta iota zeta in Hhead.
  set (width := scalar_uniform_width pa len) in Hhead.
  set (odd := scalar_aligned_odd_range pa len) in *.
  destruct (len / width_bytes width)%nat; [discriminate|].
  cbn [seq map Nat.mul Z.of_nat] in Hhead.
  rewrite bv_add_Z_0 in Hhead.
  destruct odd; cbn beta iota zeta in Hhead.
  - inversion Hhead; subst; split; reflexivity.
  - inversion Hhead; subst; split; reflexivity.
Qed.

Lemma scalar_exact_board_mmio_first_check cs eff acc pa len :
  (0 < len)%nat ->
  let chunk := scalar_uniform_width pa len in
  let allowed := negb (scalar_aligned_odd_range pa len) &&
    pmp_check (csr_pmp cs) eff pa chunk acc in
  exists rest,
    scalar_physical_checks cs eff acc pa len pma_mmio_attrs =
      (pa, chunk, allowed) :: rest.
Proof.
  intros Hlen chunk allowed.
  pose proof (scalar_uniform_width_covers pa len) as Hcovers.
  change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcovers.
  assert (Hhead : exists decision rest,
    scalar_physical_checks cs eff acc pa len pma_mmio_attrs =
      (pa, chunk, decision) :: rest).
  { unfold scalar_physical_checks. cbv beta iota zeta. fold chunk.
    destruct (len / width_bytes chunk)%nat as [|n].
    - simpl in Hcovers. lia.
    - cbn [seq map Nat.mul Z.of_nat]. rewrite bv_add_Z_0.
      eexists _, _. reflexivity. }
  destruct Hhead as (decision & rest & Hhead).
  destruct (scalar_exact_board_mmio_first_check_decision cs eff acc pa len chunk
    decision rest Hhead) as [_ Hallowed].
  exists rest. unfold allowed. now rewrite <- Hallowed.
Qed.
