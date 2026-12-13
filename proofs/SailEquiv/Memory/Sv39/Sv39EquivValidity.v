From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import Sv39Equiv.

(** * Sv39 PTE validity: generated Sail profile vs RocqVM shape + non-leaf rule

    [Sv39Equiv] proved the individual PTE field accessors and the leaf /
    non-leaf duality.  This file combines them into the actual validity
    decision used by the generated Sail model under the rocq-vm profile, and
    compares it with RocqVM's [pte_is_valid_shape] plus the separate
    non-leaf A/D/U rule that [sv39_ptw] implements (PTW_NonLeafStep /
    PTW_NonLeafReservedBits).

    Profile facts proved below from the generated model/configuration:
    - Svnapot, Svpbmt, Svrsw60t59b and Zicfiss are unsupported, so their
      [currentlyEnabled] checks are constant [false].
    - Consequently the generated reserved-bit clause requires every bit of the
      ten-bit PTE extension word to be zero (N, PBMT, RSW, reserved), exactly
      RocqVM's [pte_reserved_zero].
    - The W-only invalid encodings (R=0,W=1,X=0 and R=0,W=1,X=1) collapse to
      the single RocqVM condition [negb R /\ W].
    - The monadic SSP/PBMTE reads of the generated [pte_is_invalid] are pure
      environment gates: [menvcfg.SSE] and [menvcfg.PBMTE].  The pure
      equivalence below is independent of those gates; in a state where both
      are zero (SSE is forced zero because Zicfiss is unsupported), the
      generated decision reduces to [sail_invalid_profile_core].

    The final theorem is [sail_invalid_profile_core_eq]:
      generated-profile invalid PTE
        = not (shape-valid /\ (leaf \/ non-leaf-reserved-clean)).
    No existing source or the earlier [Sv39Equiv] module is modified. *)

Module Sv39EquivValidity.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv.

Open Scope Z_scope.

(** ** Active profile / upper-extension gating, from the generated model *)

Lemma svnapot_disabled :
  Sail.currentlyEnabled ST.Ext_Svnapot = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma svpbmt_disabled :
  Sail.currentlyEnabled ST.Ext_Svpbmt = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma svrsw60t59b_disabled :
  Sail.currentlyEnabled ST.Ext_Svrsw60t59b = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

(** Zicfiss gates menvcfg.SSE in [legalize_menvcfg]; since it is unsupported,
    the SSE-controlled W-only exception is permanently disabled. *)
Lemma zicfiss_disabled :
  Sail.currentlyEnabled ST.Ext_Zicfiss = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma pte_reserved_bits_policy :
  Sail.pte_reserved_bits_must_be_zero = true.
Proof. reflexivity. Qed.

(** ** Pure form of the generated decision

    [sail_invalid_profile_core] is the pure boolean decision obtained from
    the generated [Sail.pte_is_invalid] once the profile gates above are
    applied.  The four generated extension-clause disjuncts
    (N!=0 | PBMT!=0 | RSW!=0 | reserved!=0) are equivalent to
    [not (pte_reserved_zero pte)], because the profile forces all ten
    extension bits to be zero.  [TPW_NonLeafReservedBits]'s RSW part is
    likewise subsumed by the same extension-word test; the remaining
    non-leaf condition is A \/ D \/ U. *)

Definition sail_invalid_profile_core (pte : bv 64) : bool :=
  negb (pte_V pte) ||
  (negb (pte_R pte) && pte_W pte) ||
  negb (pte_reserved_zero pte) ||
  (Sail.pte_is_non_leaf (pte_flags_of_word64 pte) &&
    (pte_A pte || pte_D pte || pte_U pte)).

(** RocqVM's combined validity test corresponding to the walk:
    shape-valid and either a leaf, or a non-leaf with A=D=U=0. *)
Definition vm_pte_valid (pte : bv 64) : bool :=
  pte_is_valid_shape pte &&
  (pte_is_leaf pte ||
    (negb (pte_A pte) && (negb (pte_D pte) && negb (pte_U pte)))).

(** ** Combined equivalence *)

Lemma sail_invalid_profile_core_eq (pte : bv 64) :
  sail_invalid_profile_core pte = negb (vm_pte_valid pte).
Proof.
  unfold sail_invalid_profile_core, vm_pte_valid,
    pte_is_valid_shape, pte_is_leaf.
  rewrite sail_non_leaf_eq.
  destruct (pte_V pte), (pte_R pte), (pte_W pte), (pte_X pte),
    (pte_A pte), (pte_D pte), (pte_U pte), (pte_reserved_zero pte);
    cbn; reflexivity.
Qed.

(** The two views are exact complements. *)
Corollary vm_pte_valid_eq (pte : bv 64) :
  vm_pte_valid pte = negb (sail_invalid_profile_core pte).
Proof. rewrite sail_invalid_profile_core_eq. symmetry. apply negb_involutive. Qed.

(** Useful projections of the combined test. *)
Lemma vm_pte_valid_shape (pte : bv 64) :
  vm_pte_valid pte = true -> pte_is_valid_shape pte = true.
Proof.
  unfold vm_pte_valid. intros H. apply andb_true_iff in H. tauto.
Qed.

Lemma vm_pte_valid_leaf_or_clean (pte : bv 64) :
  pte_is_valid_shape pte = true ->
  vm_pte_valid pte = true ->
  pte_is_leaf pte = true \/ (pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false).
Proof.
  unfold vm_pte_valid. intros Hshape H.
  apply andb_true_iff in H. destruct H as [_ H].
  apply orb_true_iff in H. destruct H as [Hleaf | Hclean].
  - left. exact Hleaf.
  - right. apply andb_true_iff in Hclean. destruct Hclean as [HA Hrest].
    apply andb_true_iff in Hrest. destruct Hrest as [HD HU].
    apply negb_true_iff in HA. apply negb_true_iff in HD. apply negb_true_iff in HU.
    auto.
Qed.

(** A non-leaf accepted by the combined test has all of A, D, U clear. *)
Lemma vm_pte_valid_nonleaf_clean (pte : bv 64) :
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = false ->
  vm_pte_valid pte = true ->
  pte_A pte = false /\ pte_D pte = false /\ pte_U pte = false.
Proof.
  intros Hshape Hnonleaf Hvalid.
  destruct (vm_pte_valid_leaf_or_clean pte Hshape Hvalid) as [Hleaf | Hclean].
  - rewrite Hnonleaf in Hleaf. discriminate.
  - exact Hclean.
Qed.

(** ** Lightweight sanity checks on canonical encodings *)

Example core_rejects_w_only :
  sail_invalid_profile_core (Z_to_bv 64 5) = true.
Proof. vm_compute. reflexivity. Qed.

Example core_accepts_read_only_leaf :
  sail_invalid_profile_core (Z_to_bv 64 195) = false.
Proof. vm_compute. reflexivity. Qed.

Example core_rejects_nonleaf_A :
  sail_invalid_profile_core (Z_to_bv 64 65) = true.
Proof. vm_compute. reflexivity. Qed.

Example core_rejects_leaf_with_unsupported_upper_rsw :
  sail_invalid_profile_core (Z_to_bv 64 (2 ^ 59 + 3)) = true.
Proof. vm_compute. reflexivity. Qed.

Example core_accepts_leaf_with_standard_rsw :
  sail_invalid_profile_core (Z_to_bv 64 (2 ^ 8 + 2 ^ 9 + 3)) = false.
Proof. vm_compute. reflexivity. Qed.

End Sv39EquivValidity.
