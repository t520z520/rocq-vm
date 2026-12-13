(** * Native PMP chunk plan for an unaligned translated SIG doubleword store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessWritePmpFault.

Import ListNotations.
Open Scope Z_scope.

Local Lemma nth_error_map_seq_index {A} (f : nat -> A) n i :
  (i < n)%nat -> nth_error (map f (seq 0 n)) i = Some (f i).
Proof.
  intros Hi. rewrite nth_error_map, nth_error_seq.
  assert ((i <? n)%nat = true) by now apply Nat.ltb_lt.
  rewrite H. cbn. reflexivity.
Qed.

(** A W8 access cannot use the odd-width byte scan. The physical checks are
    exactly the ordered native-width PMP chunks, for all three possible
    unaligned chunk widths. *)
Theorem scalar_sig_misaligned_w8_pmp_chunk_plan cs eff pa :
  is_aligned pa W8 = false ->
  exists count,
    Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
      ST.returnM (count, width_bytes_Z (scalar_uniform_width pa 8%nat)) /\
    scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs =
      map (fun i =>
        let addr := @add_vec_int 64 pa
          (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa 8%nat)) in
        (addr, scalar_uniform_width pa 8%nat,
          pmp_check (csr_pmp cs) eff addr (scalar_uniform_width pa 8%nat) AccStore))
      (seq 0 (Z.to_nat count)).
Proof.
  intros Hmis.
  assert (Hodd : scalar_aligned_odd_range pa 8 = false).
  { unfold scalar_aligned_odd_range. rewrite Bool.andb_false_r. reflexivity. }
  destruct (sail_scalar_native_plan_agrees cs eff AccStore pa 8 pma_mmio_attrs
    ltac:(lia) Hodd) as (count & Hsplit & Hchecks).
  exists count. split; [exact Hsplit|].
  rewrite Hchecks. apply map_ext. intro i.
  rewrite sail_scalar_address_offset. reflexivity.
Qed.

(** The planner's first denied chunk identifies the fault address and keeps
    every earlier native-width chunk PMP-allowed. *)
Theorem scalar_sig_misaligned_w8_first_pmp_chunk cs eff pa fault :
  is_aligned pa W8 = false ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs) = Some fault ->
  exists count denied chunk,
    Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CanSplit =
      ST.returnM (count, width_bytes_Z chunk) /\
    (0 <= denied < count)%Z /\
    fault = @add_vec_int 64 pa (denied * width_bytes_Z chunk) /\
    pmp_check (csr_pmp cs) eff fault chunk AccStore = false /\
    (forall i, 0 <= i < denied ->
      pmp_check (csr_pmp cs) eff
        (@add_vec_int 64 pa (i * width_bytes_Z chunk)) chunk AccStore = true).
Proof.
  intros Hmis Hdenied.
  destruct (scalar_sig_misaligned_w8_pmp_chunk_plan cs eff pa Hmis)
    as (count & Hsplit & Hchecks).
  destruct (scalar_first_denied_index _ _ Hdenied)
    as (index & checked_width & Hentry & Hprefix).
  assert (Hcount : (index < Z.to_nat count)%nat).
  { assert (Hsome : nth_error
      (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs) index <> None)
      by (rewrite Hentry; discriminate).
    apply nth_error_Some in Hsome. rewrite Hchecks, length_map, length_seq in Hsome.
    exact Hsome. }
  rewrite Hchecks in Hentry.
  rewrite nth_error_map_seq_index in Hentry by exact Hcount.
  cbn in Hentry.
  injection Hentry as Haddr Hwidth Hdecision.
  subst checked_width.
  exists count, (Z.of_nat index), (scalar_uniform_width pa 8%nat).
  split; [exact Hsplit|].
  split.
  - split; [lia|].
    apply Nat2Z.inj_lt in Hcount.
    rewrite Z2Nat.id in Hcount by lia.
    exact Hcount.
  - split.
    + symmetry. exact Haddr.
    + split.
      * rewrite <- Haddr. exact Hdecision.
      * intros i Hi.
    assert (Hnat : (Z.to_nat i < index)%nat) by lia.
    assert (Hentry' : nth_error
      (scalar_physical_checks cs eff AccStore pa 8 pma_mmio_attrs) (Z.to_nat i) =
        Some (@add_vec_int 64 pa (Z.of_nat (Z.to_nat i) *
          width_bytes_Z (scalar_uniform_width pa 8%nat)),
          scalar_uniform_width pa 8%nat,
          pmp_check (csr_pmp cs) eff
            (@add_vec_int 64 pa (Z.of_nat (Z.to_nat i) *
              width_bytes_Z (scalar_uniform_width pa 8%nat)))
            (scalar_uniform_width pa 8%nat) AccStore)).
    { rewrite Hchecks, nth_error_map_seq_index; [reflexivity|].
      lia. }
    specialize (Hprefix (Z.to_nat i) _ Hnat Hentry').
    cbn in Hprefix.
    rewrite Z2Nat.id in Hprefix by lia.
    exact Hprefix.
Qed.
