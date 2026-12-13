(* ========================================================================= *)
(* Single active unlocked TOR entry: pure range and access bridge             *)
(* ========================================================================= *)

(* This file deliberately stops at the symbolic pure bridge.  It relates the
   handwritten PmpState fields and the generated Sail state through
   [R_pmp_tor0], with entry 0 explicitly active TOR, non-empty, and unlocked,
   and every other handwritten and Sail entry explicitly OFF.  It then proves
   the handwritten [pmp_check] decision equals a decision expressed with the
   actual Sail pure functions [pmpRangeMatch] and [pmpCheckRWX]'s permission
   projection.  It does not claim a full Sail [pmpCheck] run for this state;
   the local loop runner for that remains in the all-OFF integration. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions fin finite.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import PmpEquiv.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Definition pmp0 : Fin.t 16 := Fin.of_nat_lt (Nat.lt_0_succ 15).

Definition pmp_match_to_sail (m : PmpMatch) : ST.pmpAddrMatch :=
  match m with
  | PmpNoMatch => ST.PMP_NoMatch
  | PmpPartialMatch => ST.PMP_PartialMatch
  | PmpFullMatch => ST.PMP_Match
  end.

Definition sail_match_to_pmp (m : ST.pmpAddrMatch) : PmpMatch :=
  match m with
  | ST.PMP_NoMatch => PmpNoMatch
  | ST.PMP_PartialMatch => PmpPartialMatch
  | ST.PMP_Match => PmpFullMatch
  end.

Lemma bool_decide_Zle (a b : Z) :
  bool_decide (a <= b) = Z.leb a b.
Proof.
  apply Bool.eq_iff_eq_true. split; intro H.
  - apply Z.leb_le. apply bool_decide_eq_true in H. exact H.
  - apply bool_decide_eq_true. apply Z.leb_le. exact H.
Qed.

Lemma pmp_match_range_sail lo hi addr len :
  pmp_match_range (Some (lo, hi)) addr len =
    sail_match_to_pmp (Sail.pmpRangeMatch lo hi addr len).
Proof.
  unfold pmp_match_range, Sail.pmpRangeMatch, pmp_match_to_sail.
  rewrite bool_decide_or, bool_decide_and;
    try (apply _); try (apply _).
  rewrite !bool_decide_Zle.
  destruct (Z.leb (addr + len) lo) eqn:H1;
    destruct (Z.leb hi addr) eqn:H2;
    destruct (Z.leb lo addr) eqn:H3;
    destruct (Z.leb (addr + len) hi) eqn:H4;
    cbn; try reflexivity.
Qed.

Lemma pmp_entry_range_tor0 (st : PmpState) :
  pmpcfg_mode (pmp_cfg st pmp0) = PmpTOR ->
  0 < Z.shiftl (bv_unsigned (pmp_addr st pmp0)) 2 ->
  pmp_entry_range st pmp0 = Some (0, Z.shiftl (bv_unsigned (pmp_addr st pmp0)) 2).
Proof.
  intros Hmode Hpos.
  unfold pmp_entry_range.
  rewrite Hmode.
  cbn [Fin.to_nat].
  cbn.
  assert (Hb : bool_decide (0 < Z.shiftl (bv_unsigned (pmp_addr st 0)) 2) = true).
  { apply bool_decide_eq_true. exact Hpos. }
  rewrite Hb. reflexivity.
Qed.


(* ========================================================================= *)
(* Permission bridge: Sail PMP R/W/X extraction is the handwritten view      *)
(* ========================================================================= *)

Lemma eq_vec_one_eq_bit (b : mword 1) :
  eq_vec b (Z_to_bv (Z.to_N 1) 1) = bv_bit b 0.
Proof.
  destruct b as [u Hu].
  change (eq_vec (@BV (Z.to_N 1) u Hu) (Z_to_bv (Z.to_N 1) 1) =
          Z.testbit u 0).
  pose proof (bv_unsigned_in_range (Z.to_N 1) (@BV (Z.to_N 1) u Hu)) as Hr.
  change (0 <= u < bv_modulus (Z.to_N 1))%Z in Hr.
  unfold bv_modulus in Hr. cbn in Hr.
  destruct u as [|p|p].
  - cbn. reflexivity.
  - destruct p; cbn in *; try lia. cbn. reflexivity.
  - cbn in Hr; lia.
Qed.

Local Ltac solve_pmp_slice :=
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl; reflexivity.

Lemma sail_slice_pmp_r cfg :
  @subrange_vec_dec 8 cfg 0 0 = bv_extract 0 1 cfg.
Proof. solve_pmp_slice. Qed.

Lemma sail_slice_pmp_w cfg :
  @subrange_vec_dec 8 cfg 1 1 = bv_extract 1 1 cfg.
Proof. solve_pmp_slice. Qed.

Lemma sail_slice_pmp_x cfg :
  @subrange_vec_dec 8 cfg 2 2 = bv_extract 2 1 cfg.
Proof. solve_pmp_slice. Qed.

Lemma bv_bit_extract n (cfg : bv n) k :
  bv_bit (bv_extract k 1 cfg) 0 = bv_bit cfg k.
Proof.
  unfold bv_bit.
  rewrite bv_extract_unsigned.
  change (Z.of_N 0) with 0.
  change (bv_wrap 1 (bv_unsigned cfg ≫ Z.of_N k)) with
    ((bv_unsigned cfg ≫ Z.of_N k) mod 2 ^ 1).
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  replace (0 + Z.of_N k) with (Z.of_N k) by lia. reflexivity.
Qed.

Lemma sail_R_eq cfg :
  eq_vec (Sail._get_Pmpcfg_ent_R cfg) (Z_to_bv (Z.to_N 1) 1) =
    pmpcfg_R cfg.
Proof.
  unfold Sail._get_Pmpcfg_ent_R, pmpcfg_R.
  rewrite sail_slice_pmp_r, eq_vec_one_eq_bit, bv_bit_extract. reflexivity.
Qed.

Lemma sail_W_eq cfg :
  eq_vec (Sail._get_Pmpcfg_ent_W cfg) (Z_to_bv (Z.to_N 1) 1) =
    pmpcfg_W cfg.
Proof.
  unfold Sail._get_Pmpcfg_ent_W, pmpcfg_W.
  rewrite sail_slice_pmp_w, eq_vec_one_eq_bit, bv_bit_extract. reflexivity.
Qed.

Lemma sail_X_eq cfg :
  eq_vec (Sail._get_Pmpcfg_ent_X cfg) (Z_to_bv (Z.to_N 1) 1) =
    pmpcfg_X cfg.
Proof.
  unfold Sail._get_Pmpcfg_ent_X, pmpcfg_X.
  rewrite sail_slice_pmp_x, eq_vec_one_eq_bit, bv_bit_extract. reflexivity.
Qed.

Lemma sail_perm_eq cfg acc :
  Sail.pmpCheckRWX cfg (pmp_sail_access acc) =
    ST.returnM (pmp_perm_ok cfg acc).
Proof.
  destruct acc; cbn [Sail.pmpCheckRWX pmp_sail_access pmp_perm_ok];
    try rewrite sail_R_eq; try rewrite sail_W_eq; try rewrite sail_X_eq;
    reflexivity.
Qed.

Lemma all_pmp_head : all_pmp_indices = pmp0 :: tail all_pmp_indices.
Proof. reflexivity. Qed.

Definition pmp_tor0_decide (st : PmpState) (priv : PrivilegeMode)
    (addr len : Z) (acc : AccessType) : bool :=
  match pmp_match_range (pmp_entry_range st pmp0) addr len with
  | PmpNoMatch => match priv with PrivM => true | PrivS | PrivU => false end
  | PmpPartialMatch => false
  | PmpFullMatch =>
      let cfg := pmp_cfg st pmp0 in
      match priv with
      | PrivM => if pmpcfg_L cfg then pmp_perm_ok cfg acc else true
      | PrivS | PrivU => pmp_perm_ok cfg acc
      end
  end.

Lemma pmp_check_loop_head_tor0 st priv addr len acc :
  (forall i, In i (tail all_pmp_indices) ->
    pmpcfg_mode (pmp_cfg st i) = PmpOFF) ->
  pmp_check_loop st priv addr len acc all_pmp_indices =
    pmp_tor0_decide st priv addr len acc.
Proof.
  intro Hrest.
  unfold pmp_tor0_decide.
  change all_pmp_indices with (pmp0 :: tail all_pmp_indices).
  cbn [pmp_check_loop].
  destruct (pmp_match_range (pmp_entry_range st pmp0) addr len).
  - apply pmp_check_loop_all_off. exact Hrest.
  - reflexivity.
  - reflexivity.
Qed.

Lemma pmp0_not_in_tail : ~ In pmp0 (tail all_pmp_indices).
Proof.
  intro H.
  unfold all_pmp_indices, pmp0, tail in H.
  cbn in H.
  repeat (destruct H as [H|H]; [discriminate|]).
  contradiction.
Qed.

Definition sail_pmpcfg (s : ST.regstate) (i : Z) : mword 8 :=
  Values.vec_access_dec
    (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i.

Definition sail_pmpaddr (s : ST.regstate) (i : Z) : mword 64 :=
  Values.vec_access_dec
    (ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s) i.

Record R_pmp_tor0 (st : PmpState) (s : ST.regstate) : Prop := {
  r_cfg0 : pmp_cfg st pmp0 = sail_pmpcfg s 0;
  r_addr0 : pmp_addr st pmp0 = sail_pmpaddr s 0;
  r_mode0 : pmpcfg_mode (pmp_cfg st pmp0) = PmpTOR;
  r_unlocked0 : pmpcfg_L (pmp_cfg st pmp0) = false;
  r_nonempty0 : 0 < Z.shiftl (bv_unsigned (pmp_addr st pmp0)) 2;
  r_sail_mode0 : Sail._get_Pmpcfg_ent_A (sail_pmpcfg s 0) = Z_to_bv 2 1;
  r_sail_unlocked0 : Sail.pmpLocked (sail_pmpcfg s 0) = false;
  r_rest_off : forall i, i <> pmp0 -> pmpcfg_mode (pmp_cfg st i) = PmpOFF;
  r_sail_rest_off : forall i, 0 <= i < 16 -> i <> 0 ->
      Sail._get_Pmpcfg_ent_A (sail_pmpcfg s i) = Z_to_bv 2 0;
}.

Definition pmp_tor0_sail_decide (cfg0 : mword 8) (addr0 : mword 64)
    (priv : PrivilegeMode) (addr len : Z) (acc : AccessType) : bool :=
  match sail_match_to_pmp
          (Sail.pmpRangeMatch 0 (Z.shiftl (bv_unsigned addr0) 2) addr len) with
  | PmpNoMatch => match priv with PrivM => true | PrivS | PrivU => false end
  | PmpPartialMatch => false
  | PmpFullMatch =>
      match priv with
      | PrivM => if pmpcfg_L cfg0 then pmp_perm_ok cfg0 acc else true
      | PrivS | PrivU => pmp_perm_ok cfg0 acc
      end
  end.

Lemma R_pmp_tor0_rest_off st s (H : R_pmp_tor0 st s) :
  forall i, In i (tail all_pmp_indices) ->
    pmpcfg_mode (pmp_cfg st i) = PmpOFF.
Proof.
  intros i Hin. apply (r_rest_off st s H). intro Heq.
  apply pmp0_not_in_tail. now subst i.
Qed.

Theorem pmp_check_tor0_sail st s priv pa w acc (H : R_pmp_tor0 st s) :
  pmp_check st priv pa w acc =
    pmp_tor0_sail_decide (sail_pmpcfg s 0) (sail_pmpaddr s 0)
      priv (bv_unsigned pa) (width_bytes_Z w) acc.
Proof.
  unfold pmp_check.
  rewrite pmp_check_loop_head_tor0.
  2: { exact (R_pmp_tor0_rest_off st s H). }
  unfold pmp_tor0_decide, pmp_tor0_sail_decide.
  rewrite (pmp_entry_range_tor0 st (r_mode0 st s H) (r_nonempty0 st s H)).
  rewrite (r_addr0 st s H), (r_cfg0 st s H).
  rewrite pmp_match_range_sail.
  reflexivity.
Qed.

Corollary pmp_check_tor0_sail_unlocked st s priv pa w acc (H : R_pmp_tor0 st s) :
  pmp_check st priv pa w acc =
    match sail_match_to_pmp
            (Sail.pmpRangeMatch 0
              (Z.shiftl (bv_unsigned (sail_pmpaddr s 0)) 2)
              (bv_unsigned pa) (width_bytes_Z w)) with
    | PmpNoMatch => match priv with PrivM => true | PrivS | PrivU => false end
    | PmpPartialMatch => false
    | PmpFullMatch =>
        match priv with
        | PrivM => true
        | PrivS | PrivU => pmp_perm_ok (sail_pmpcfg s 0) acc
        end
    end.
Proof.
  rewrite (pmp_check_tor0_sail st s priv pa w acc H).
  unfold pmp_tor0_sail_decide.
  destruct (sail_match_to_pmp
    (Sail.pmpRangeMatch 0 (Z.shiftl (bv_unsigned (sail_pmpaddr s 0)) 2)
      (bv_unsigned pa) (width_bytes_Z w))).
  - reflexivity.
  - reflexivity.
  - destruct priv; cbn [pmpcfg_L].
    + reflexivity.
    + reflexivity.
    + rewrite <- (r_cfg0 st s H), (r_unlocked0 st s H). reflexivity.
Qed.
