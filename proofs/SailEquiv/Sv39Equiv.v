From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.

(** * Pure Sv39 PTE field/leaf equivalence with the generated Sail model

    This file compares the bit-field helpers in [RocqVM.ISA.Sv39] against the
    accessors that the Sail-to-Rocq translator generated in
    [Riscv.sail_riscv] / [Riscv.sail_riscv_types].  It only proves pure
    statements, so everything is fast and symbolic.

    Main results:
    - every PTE permission/status flag (V,R,W,X,U,G,A,D) agrees with the
      corresponding [Sail._get_PTE_Flags_*] accessor;
    - [pte_ppn] agrees with [Sail.PPN_of_PTE];
    - the three Sv39 [satp] fields agree with [Sail._get_Satp64_*];
    - [pte_is_leaf] is the negation of [Sail.pte_is_non_leaf] on every PTE
      accepted by [pte_is_valid_shape];
    - [pte_reserved_zero] is exactly "the whole 10-bit Sail PTE extension
      word is zero".

    A caveat is recorded at the end ([nonleaf_reserved_gap]): the generated
    Sail validity check additionally rejects *non-leaf* PTEs with A/D/U set,
    while [pte_is_valid_shape] leaves that to the separate
    [PTW_NonLeafReservedBits] rule in [src/ISA/Sv39.v].  No source file is
    modified here. *)

Module Sv39Equiv.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(** Sail's [mword n] and stdpp's [bv (Z.to_N n)] are definitionally the same
    type; this wrapper lets the statements below mention the Sail view. *)
Definition to_sail_word {n : Z} (w : bv (Z.to_N n)) : mword n := w.

(** The Sail code always views a 64-bit PTE through an 8-bit flag vector
    [Mk_PTE_Flags (pte[7:0])].  This is that view. *)
Definition pte_flags_of_word64 (pte : bv 64) : mword 8 :=
  Sail.Mk_PTE_Flags (subrange_vec_dec (@to_sail_word 64 pte) 7 0).

(** A low slice of a concrete width/shift reduces to [bv_extract]. *)
Local Ltac solve_slice :=
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx, MachineWord.slice;
  rewrite MachineWord.cast_idx_refl; reflexivity.

Lemma slice_pte_flags (pte : bv 64) :
  @subrange_vec_dec 64 pte 7 0 = bv_extract 0 8 pte.
Proof. solve_slice. Qed.

Lemma slice_ppn (pte : bv 64) :
  @subrange_vec_dec 64 pte 53 10 = bv_extract 10 44 pte.
Proof. solve_slice. Qed.

Lemma slice_satp_mode (satp : bv 64) :
  @subrange_vec_dec 64 satp 63 60 = bv_extract 60 4 satp.
Proof. solve_slice. Qed.

Lemma slice_satp_asid (satp : bv 64) :
  @subrange_vec_dec 64 satp 59 44 = bv_extract 44 16 satp.
Proof. solve_slice. Qed.

Lemma slice_satp_ppn (satp : bv 64) :
  @subrange_vec_dec 64 satp 43 0 = bv_extract 0 44 satp.
Proof. solve_slice. Qed.

Lemma slice_bit0_8 (v : bv 8) :
  @subrange_vec_dec 8 v 0 0 = bv_extract 0 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit1_8 (v : bv 8) :
  @subrange_vec_dec 8 v 1 1 = bv_extract 1 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit2_8 (v : bv 8) :
  @subrange_vec_dec 8 v 2 2 = bv_extract 2 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit3_8 (v : bv 8) :
  @subrange_vec_dec 8 v 3 3 = bv_extract 3 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit4_8 (v : bv 8) :
  @subrange_vec_dec 8 v 4 4 = bv_extract 4 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit5_8 (v : bv 8) :
  @subrange_vec_dec 8 v 5 5 = bv_extract 5 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit6_8 (v : bv 8) :
  @subrange_vec_dec 8 v 6 6 = bv_extract 6 1 v.
Proof. solve_slice. Qed.
Lemma slice_bit7_8 (v : bv 8) :
  @subrange_vec_dec 8 v 7 7 = bv_extract 7 1 v.
Proof. solve_slice. Qed.

(** Reading a single bit of the low byte agrees with reading the
    corresponding bit of the full 64-bit PTE. *)
Lemma bv_bit_extract_low (n w i : N) (x : bv n) (Hi : (i < w)%N) :
  bv_bit (@bv_extract n 0 w x) i = bv_bit x i.
Proof.
  unfold bv_bit.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  unfold bv_wrap, bv_modulus.
  rewrite Z.testbit_mod_pow2 by lia.
  replace (Z.of_N i <? Z.of_N w) with true
    by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

(** The [= 1] test of a one-bit [bv_extract] is exactly [bv_bit]. *)
Lemma sail_one_test_bit (n i : N) (x : bv n) :
  @eq_vec 1 (@bv_extract n i 1 x) ('b"1") = bv_bit x i.
Proof.
  assert (Hv : bv_unsigned (@bv_extract n i 1 x) = Z.b2z (bv_bit x i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit x i) eqn:E; cbn in Hv |- *.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (bv_extract i 1 x) = 1) in H.
    rewrite Hv in H. cbn in H. discriminate H.
Qed.

(** [Sail.bit_to_bool] of a one-bit [bv_extract] is exactly [bv_bit]. *)
Lemma bit_to_bool_extract (n : N) (i : N) (x : bv n) :
  Sail.bit_to_bool (@bv_extract n i 1 x) = bv_bit x i.
Proof.
  unfold Sail.bit_to_bool, Sail.bool_bit_backwards.
  rewrite sail_one_test_bit.
  destruct (bv_bit x i); reflexivity.
Qed.

(** The corresponding [= 0] test, used both for [pte_is_non_leaf] and for
    Sail's reserved-bit checks. *)
Lemma sail_zero_test_bit (n i : N) (x : bv n) :
  @eq_vec 1 (@bv_extract n i 1 x) ('b"0") = negb (bv_bit x i).
Proof.
  assert (Hv : bv_unsigned (@bv_extract n i 1 x) = Z.b2z (bv_bit x i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit x i) eqn:E; cbn in Hv |- *.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (@bv_extract n i 1 x) = 0) in H.
    rewrite Hv in H. discriminate H.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
Qed.

Lemma pte_flags_of_word64_eq (pte : bv 64) :
  pte_flags_of_word64 pte = bv_extract 0 8 pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, to_sail_word.
  rewrite slice_pte_flags. reflexivity.
Qed.

(** ** PTE flag accessors *)

Lemma pte_V_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_V (pte_flags_of_word64 pte)) = pte_V pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_V, to_sail_word.
  rewrite slice_pte_flags, slice_bit0_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_R_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_R (pte_flags_of_word64 pte)) = pte_R pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_R, to_sail_word.
  rewrite slice_pte_flags, slice_bit1_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_W_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_W (pte_flags_of_word64 pte)) = pte_W pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_W, to_sail_word.
  rewrite slice_pte_flags, slice_bit2_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_X_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_X (pte_flags_of_word64 pte)) = pte_X pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_X, to_sail_word.
  rewrite slice_pte_flags, slice_bit3_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_U_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_U (pte_flags_of_word64 pte)) = pte_U pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_U, to_sail_word.
  rewrite slice_pte_flags, slice_bit4_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_G_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_G (pte_flags_of_word64 pte)) = pte_G pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_G, to_sail_word.
  rewrite slice_pte_flags, slice_bit5_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_A_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_A (pte_flags_of_word64 pte)) = pte_A pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_A, to_sail_word.
  rewrite slice_pte_flags, slice_bit6_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

Lemma pte_D_eq (pte : bv 64) :
  Sail.bit_to_bool (Sail._get_PTE_Flags_D (pte_flags_of_word64 pte)) = pte_D pte.
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_D, to_sail_word.
  rewrite slice_pte_flags, slice_bit7_8, bit_to_bool_extract.
  apply bv_bit_extract_low. lia.
Qed.

(** ** PPN and satp fields *)

Lemma sail_PPN_eq (pte : bv 64) :
  Sail.PPN_of_PTE (@to_sail_word 64 pte) = bv_extract 10 44 pte.
Proof.
  unfold Sail.PPN_of_PTE, to_sail_word.
  cbn.
  rewrite slice_ppn. reflexivity.
Qed.

Lemma sail_satp_mode_eq (satp : bv 64) :
  bv_unsigned (Sail._get_Satp64_Mode (Sail.Mk_Satp64 (@to_sail_word 64 satp)))
    = satp_mode satp.
Proof.
  unfold Sail._get_Satp64_Mode, Sail.Mk_Satp64, to_sail_word, satp_mode.
  rewrite slice_satp_mode. reflexivity.
Qed.

Lemma sail_satp_asid_eq (satp : bv 64) :
  Sail._get_Satp64_Asid (Sail.Mk_Satp64 (@to_sail_word 64 satp))
    = satp_asid satp.
Proof.
  unfold Sail._get_Satp64_Asid, Sail.Mk_Satp64, to_sail_word, satp_asid.
  rewrite slice_satp_asid. reflexivity.
Qed.

Lemma sail_satp_ppn_eq (satp : bv 64) :
  bv_unsigned (Sail._get_Satp64_PPN (Sail.Mk_Satp64 (@to_sail_word 64 satp)))
    = satp_ppn satp.
Proof.
  unfold Sail._get_Satp64_PPN, Sail.Mk_Satp64, to_sail_word, satp_ppn.
  rewrite slice_satp_ppn. reflexivity.
Qed.

(** ** Leaf equivalence

    Sail defines [pte_is_non_leaf] as X=0 and W=0 and R=0.  The RocqVM
    [pte_is_leaf] is R \/ X.  These differ textually only on the encoding
    R=0,W=1, which [pte_is_valid_shape] rejects, so on valid PTEs they are
    exact complements. *)

Lemma pte_R_false_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_R (pte_flags_of_word64 pte)) ('b"0")
    = negb (pte_R pte).
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_R, to_sail_word.
  rewrite slice_pte_flags, slice_bit1_8, sail_zero_test_bit.
  rewrite bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_W_false_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_W (pte_flags_of_word64 pte)) ('b"0")
    = negb (pte_W pte).
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_W, to_sail_word.
  rewrite slice_pte_flags, slice_bit2_8, sail_zero_test_bit.
  rewrite bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma pte_X_false_eq (pte : bv 64) :
  @eq_vec 1 (Sail._get_PTE_Flags_X (pte_flags_of_word64 pte)) ('b"0")
    = negb (pte_X pte).
Proof.
  unfold pte_flags_of_word64, Sail.Mk_PTE_Flags, Sail._get_PTE_Flags_X, to_sail_word.
  rewrite slice_pte_flags, slice_bit3_8, sail_zero_test_bit.
  rewrite bv_bit_extract_low by lia. reflexivity.
Qed.

Lemma sail_non_leaf_eq (pte : bv 64) :
  Sail.pte_is_non_leaf (pte_flags_of_word64 pte) =
  negb (pte_X pte) && (negb (pte_W pte) && negb (pte_R pte)).
Proof.
  unfold Sail.pte_is_non_leaf.
  rewrite pte_X_false_eq, pte_W_false_eq, pte_R_false_eq.
  reflexivity.
Qed.

Lemma pte_leaf_eq (pte : bv 64) (Hvalid : pte_is_valid_shape pte = true) :
  pte_is_leaf pte = negb (Sail.pte_is_non_leaf (pte_flags_of_word64 pte)).
Proof.
  unfold pte_is_leaf, pte_is_valid_shape in *.
  rewrite sail_non_leaf_eq.
  destruct (pte_R pte) eqn:HR, (pte_W pte) eqn:HW, (pte_X pte) eqn:HX;
    cbn in *; try (rewrite andb_false_r in Hvalid; discriminate);
    reflexivity.
Qed.

(** The validity hypothesis above cannot be dropped: for the PTE with only
    V and W set, RocqVM calls it a non-leaf while Sail calls it a leaf (Sail
    treats W=1 as leaf-ness; its separate validity check rejects the same
    encoding). *)
Lemma leaf_shape_is_necessary :
  let pte : bv 64 := Z_to_bv 64 5 in
  pte_is_valid_shape pte = false /\
  pte_is_leaf pte = false /\
  Sail.pte_is_non_leaf (pte_flags_of_word64 pte) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** Reserved-bit view

    Sail splits the top ten PTE bits into the extension word
    [N | PBMT | RSW | reserved].  RocqVM's [pte_reserved_zero] requires the
    whole extension word to be zero.  Under this build (Svpbmt, Svnapot and
    Svrsw60t59b are all unsupported) that is exactly the generated Sail
    requirement. *)

Lemma sail_ext_eq (pte : bv 64) :
  Sail.ext_bits_of_PTE (@to_sail_word 64 pte) = bv_extract 54 10 pte.
Proof.
  unfold Sail.ext_bits_of_PTE, Sail.Mk_PTE_Ext, to_sail_word.
  cbn.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx, MachineWord.slice;
  rewrite MachineWord.cast_idx_refl; reflexivity.
Qed.

Lemma pte_reserved_zero_eq_sail_ext (pte : bv 64) :
  pte_reserved_zero pte =
  bool_decide (bv_unsigned (Sail.ext_bits_of_PTE (@to_sail_word 64 pte)) = 0).
Proof.
  unfold pte_reserved_zero.
  rewrite sail_ext_eq. reflexivity.
Qed.

(** ** Recorded semantic caveat (no source change made)

    [pte_is_valid_shape] intentionally checks only the base encoding.  The
    generated Sail [pte_is_invalid] also rejects a *non-leaf* PTE whose
    A, D or U bits are set (when reserved bits must be zero).  RocqVM handles
    that in the separate [PTW_NonLeafReservedBits] constructor of
    [sv39_ptw].  The witness below is accepted by [pte_is_valid_shape], is a
    non-leaf, and has A set: a concrete PTE where the two predicates differ.

    Minimal patch suggestion (not applied): if [pte_is_valid_shape] is ever
    used as the *complete* Sail validity test, extend it with
    [negb (predicate-for-non-leaf && (pte_A || pte_D || pte_U))].  Otherwise
    keep the split and document that the walk relation supplies the remaining
    reserved-bit rule. *)

Lemma nonleaf_reserved_gap :
  let pte : bv 64 := Z_to_bv 64 65 in
  pte_is_valid_shape pte = true /\
  Sail.pte_is_non_leaf (pte_flags_of_word64 pte) = true /\
  Sail.bit_to_bool (Sail._get_PTE_Flags_A (pte_flags_of_word64 pte)) = true /\
  pte_is_leaf pte = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

End Sv39Equiv.
