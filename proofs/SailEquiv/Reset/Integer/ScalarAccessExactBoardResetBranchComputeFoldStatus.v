(** Ready-status projection for the pure exact successor fold of a reset
    compute/branch certificate.  This file proves the status facts needed
    when an arbitrary typed suffix is appended after the prefix. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From stdpp Require Import decidable.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import RvcAddiComposition DecodedBaseALU.
Import ListNotations.
Open Scope Z_scope.

Section FoldStatus.
Context `{FloatOps}.

Local Lemma reset_branch_compute_next_status ram h x :
  let next := reset_branch_compute_next_hart ram h x in
  hart_wait next = hart_wait h /\
  hart_priv next = hart_priv h /\
  csr_mie (hart_csr next) = csr_mie (hart_csr h) /\
  csr_pmp (hart_csr next) = csr_pmp (hart_csr h).
Proof.
  destruct x as [insn body rd | kind uimm rd | op rd | op imm12 rs1 rs2].
  all: unfold reset_branch_compute_next_hart.
  all: try unfold ScalarAccessExactBoardResetIntegerBranchComputePureLean.reset_branch_compute_rvc_next.
  all: try unfold ScalarAccessExactBoardResetIntegerBranchComputePureLean.reset_branch_compute_branch_next.
  all: try unfold retire_rvc_body.
  all: try unfold retire_base_alu.
  all: try unfold write_xreg.
  all: cbv beta iota zeta.
  all: try destruct (bool_decide (bv_unsigned rd = 0)).
  all: repeat split; reflexivity.
Qed.

Lemma reset_branch_compute_fold_wait_priv ram steps h :
  hart_wait (fold_left (reset_branch_compute_next_hart ram) steps h) =
    hart_wait h /\
  hart_priv (fold_left (reset_branch_compute_next_hart ram) steps h) =
    hart_priv h.
Proof.
  revert h.
  induction steps as [|x xs IH]; intros h.
  - exact (conj eq_refl eq_refl).
  - cbn [fold_left].
    pose proof (reset_branch_compute_next_status ram h x) as Hstep.
    destruct Hstep as (Hwait & Hpriv & _).
    pose proof (IH (reset_branch_compute_next_hart ram h x)) as Htail.
    destruct Htail as (Hwait_tail & Hpriv_tail).
    split.
    + etransitivity; [exact Hwait_tail|exact Hwait].
    + etransitivity; [exact Hpriv_tail|exact Hpriv].
Qed.

Lemma reset_branch_compute_fold_mie_pmp ram steps h :
  csr_mie (hart_csr (fold_left (reset_branch_compute_next_hart ram) steps h)) =
    csr_mie (hart_csr h) /\
  csr_pmp (hart_csr (fold_left (reset_branch_compute_next_hart ram) steps h)) =
    csr_pmp (hart_csr h).
Proof.
  revert h.
  induction steps as [|x xs IH]; intros h.
  - exact (conj eq_refl eq_refl).
  - cbn [fold_left].
    pose proof (reset_branch_compute_next_status ram h x) as Hstep.
    destruct Hstep as (_ & _ & Hmie & Hpmp).
    pose proof (IH (reset_branch_compute_next_hart ram h x)) as Htail.
    destruct Htail as (Hmie_tail & Hpmp_tail).
    split.
    + etransitivity; [exact Hmie_tail|exact Hmie].
    + etransitivity; [exact Hpmp_tail|exact Hpmp].
Qed.

Theorem reset_branch_compute_fold_ready ram steps h :
  reset_branch_compute_ready h ->
  reset_branch_compute_ready (fold_left (reset_branch_compute_next_hart ram) steps h).
Proof.
  intro Hready.
  pose proof (reset_branch_compute_fold_wait_priv ram steps h) as Hwait_priv.
  pose proof (reset_branch_compute_fold_mie_pmp ram steps h) as Hmie_pmp.
  destruct Hwait_priv as (Hwait & Hpriv).
  destruct Hmie_pmp as (Hmie & Hpmp).
  unfold reset_branch_compute_ready in Hready |- *.
  destruct Hready as (Hwait0 & Hpriv0 & Hmie0 & Hpmp0).
  rewrite Hwait, Hpriv, Hmie, Hpmp.
  exact (conj Hwait0 (conj Hpriv0 (conj Hmie0 Hpmp0))).
Qed.
End FoldStatus.
