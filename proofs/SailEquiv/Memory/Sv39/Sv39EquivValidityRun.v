From Stdlib Require Import ZArith Lia Bool List.
From stdpp Require Import numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import Sv39Equiv Sv39EquivValidity SailRun.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv Sv39EquivValidity.
Open Scope Z_scope.

Module Sv39EquivValidityRun.


Definition flags_of (pte : bv 64) : mword 8 := Sv39Equiv.pte_flags_of_word64 pte.
Definition ext_of (pte : bv 64) : mword 10 := Sail.ext_bits_of_PTE (@to_sail_word 64 pte).
(** [ext_of pte] is PTE bits 63:54.  Sail's [RSW_60t59b] accessor reads
    extension bits 6:5, i.e. PTE bits 60:59.  The ordinary PTE bits 9:8 are
    *not* part of [ext_bits_of_PTE] and are not constrained by
    [pte_reserved_zero]; they remain allowed. *)
Definition extN (pte : bv 64) := Sail._get_PTE_Ext_N (ext_of pte).
Definition extPBMT (pte : bv 64) := Sail._get_PTE_Ext_PBMT (ext_of pte).
Definition extRSW (pte : bv 64) := Sail._get_PTE_Ext_RSW_60t59b (ext_of pte).
Definition extRes (pte : bv 64) := Sail._get_PTE_Ext_reserved (ext_of pte).

Ltac solve_slice :=
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx, MachineWord.slice;
  rewrite MachineWord.cast_idx_refl; reflexivity.

Lemma ext_bits_are_pte_top10 (pte : bv 64) :
  ext_of pte = bv_extract 54 10 pte.
Proof. unfold ext_of. apply Sv39Equiv.sail_ext_eq. Qed.

Lemma extN_eq pte : extN pte = bv_extract 9 1 (ext_of pte).
Proof. unfold extN, Sail._get_PTE_Ext_N. solve_slice. Qed.
Lemma extPBMT_eq pte : extPBMT pte = bv_extract 7 2 (ext_of pte).
Proof. unfold extPBMT, Sail._get_PTE_Ext_PBMT. solve_slice. Qed.
Lemma extRSW_eq pte : extRSW pte = bv_extract 5 2 (ext_of pte).
Proof. unfold extRSW, Sail._get_PTE_Ext_RSW_60t59b. solve_slice. Qed.
Lemma extRes_eq pte : extRes pte = bv_extract 0 5 (ext_of pte).
Proof. unfold extRes, Sail._get_PTE_Ext_reserved. solve_slice. Qed.

Lemma zeros_unsigned (n : Z) : bv_unsigned (zeros' n) = 0.
Proof. destruct n; reflexivity. Qed.
Lemma bv_eq_zero (n : Z) (x : mword n) : x = zeros' n <-> bv_unsigned x = 0.
Proof.
  split.
  - intro H. subst. apply zeros_unsigned.
  - intro H. apply bv_eq. rewrite H. symmetry. apply zeros_unsigned.
Qed.

Lemma decomp10 (x : bv 10) :
  bv_unsigned x =
  bv_unsigned (bv_extract 9 1 x) * 512 +
  bv_unsigned (bv_extract 7 2 x) * 128 +
  bv_unsigned (bv_extract 5 2 x) * 32 +
  bv_unsigned (bv_extract 0 5 x).
Proof.
  set (z := bv_unsigned x). set (q1 := z / 32). set (q2 := z / 128). set (q3 := z / 512).
  set (a := q3 mod 2). set (b := q2 mod 4). set (c := q1 mod 4). set (d := z mod 32).
  assert (Hz : 0 <= z < 1024) by (subst z; apply bv_unsigned_in_range).
  assert (E9 : bv_unsigned (bv_extract 9 1 x) = a).
  { subst a q3. rewrite bv_extract_unsigned. cbn [bv_wrap bv_modulus].
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  assert (E7 : bv_unsigned (bv_extract 7 2 x) = b).
  { subst b q2. rewrite bv_extract_unsigned. cbn [bv_wrap bv_modulus].
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  assert (E5 : bv_unsigned (bv_extract 5 2 x) = c).
  { subst c q1. rewrite bv_extract_unsigned. cbn [bv_wrap bv_modulus].
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  assert (E0 : bv_unsigned (bv_extract 0 5 x) = d).
  { subst d. rewrite bv_extract_unsigned. cbn [bv_wrap bv_modulus].
    rewrite Z.shiftr_0_r. reflexivity. }
  assert (H1 : z = q1 * 32 + d).
  { subst q1 d. rewrite Z.mul_comm. apply Z.div_mod. lia. }
  assert (H2 : q1 = q2 * 4 + c).
  { subst q1 q2 c. change (z / 128) with (z / (32 * 4)).
    rewrite <- Z.div_div by lia. rewrite Z.mul_comm. apply Z.div_mod. lia. }
  assert (H3 : q2 = q3 * 4 + b).
  { subst q2 q3 b. change (z / 512) with (z / (128 * 4)).
    rewrite <- Z.div_div by lia. rewrite Z.mul_comm. apply Z.div_mod. lia. }
  assert (H4 : q3 = a).
  { subst q3 a. symmetry. apply Z.mod_small. split; [lia|].
    apply Z.div_lt_upper_bound; lia. }
  rewrite E9, E7, E5, E0. subst z. lia.
Qed.

Lemma ext_decomp (pte : bv 64) :
  bv_unsigned (ext_of pte) =
  bv_unsigned (extN pte) * 512 +
  bv_unsigned (extPBMT pte) * 128 +
  bv_unsigned (extRSW pte) * 32 +
  bv_unsigned (extRes pte).
Proof.
  rewrite extN_eq, extPBMT_eq, extRSW_eq, extRes_eq.
  apply decomp10.
Qed.

Definition ext_bad (pte : bv 64) : bool :=
  neq_vec (extN pte) (zeros' 1) ||
  neq_vec (extPBMT pte) (zeros' 2) ||
  neq_vec (extRSW pte) (zeros' 2) ||
  neq_vec (extRes pte) (zeros' 5).

Lemma neq_vec_true_iff {n : Z} (x y : mword n) : neq_vec x y = true <-> x <> y.
Proof. unfold neq_vec. rewrite negb_true_iff. apply eq_vec_false_iff. Qed.

Lemma neq_vec_zero_iff {n : Z} (x : mword n) :
  neq_vec x (zeros' n) = true <-> bv_unsigned x <> 0.
Proof.
  rewrite neq_vec_true_iff. split.
  - intros Hx Hz. apply Hx. apply (proj2 (bv_eq_zero n x)). exact Hz.
  - intros Hx Hy. apply Hx. apply (proj1 (bv_eq_zero n x)). exact Hy.
Qed.

Lemma field_bounds pte :
  0 <= bv_unsigned (extN pte) < 2 /\
  0 <= bv_unsigned (extPBMT pte) < 4 /\
  0 <= bv_unsigned (extRSW pte) < 4 /\
  0 <= bv_unsigned (extRes pte) < 32.
Proof.
  assert (HN : 0 <= bv_unsigned (extN pte) < 2).
  { pose proof (bv_unsigned_in_range 1 (extN pte)) as H. vm_compute in H. exact H. }
  assert (HP : 0 <= bv_unsigned (extPBMT pte) < 4).
  { pose proof (bv_unsigned_in_range 2 (extPBMT pte)) as H. vm_compute in H. exact H. }
  assert (HR : 0 <= bv_unsigned (extRSW pte) < 4).
  { pose proof (bv_unsigned_in_range 2 (extRSW pte)) as H. vm_compute in H. exact H. }
  assert (HS : 0 <= bv_unsigned (extRes pte) < 32).
  { pose proof (bv_unsigned_in_range 5 (extRes pte)) as H. vm_compute in H. exact H. }
  auto.
Qed.

Lemma ext_sum_zero (pte : bv 64) (Hz : bv_unsigned (ext_of pte) = 0) :
  bv_unsigned (extN pte) = 0 /\
  bv_unsigned (extPBMT pte) = 0 /\
  bv_unsigned (extRSW pte) = 0 /\
  bv_unsigned (extRes pte) = 0.
Proof.
  pose proof (field_bounds pte) as [HN [HP [HR HS]]].
  rewrite ext_decomp in Hz. lia.
Qed.

Lemma ext_bad_eq_reserved (pte : bv 64) :
  ext_bad pte = negb (pte_reserved_zero pte).
Proof.
  unfold ext_bad.
  rewrite pte_reserved_zero_eq_sail_ext.
  apply eq_true_iff_eq. split.
  - intro Hbad.
    apply Bool.negb_true_iff. apply bool_decide_eq_false.
    intro Hz.
    repeat rewrite orb_true_iff in Hbad.
    repeat match type of Hbad with _ \/ _ => destruct Hbad as [Hbad|Hbad] end.
    all: apply neq_vec_zero_iff in Hbad;
      pose proof (ext_sum_zero pte Hz) as [Ha [Hb [Hc Hd]]];
      exfalso; apply Hbad; assumption.
  - intro Hneg.
    apply Bool.negb_true_iff in Hneg. apply bool_decide_eq_false in Hneg.
    pose proof (field_bounds pte) as [HN [HP [HR HS]]].
    assert (Hsome : bv_unsigned (extN pte) <> 0 \/
      bv_unsigned (extPBMT pte) <> 0 \/
      bv_unsigned (extRSW pte) <> 0 \/
      bv_unsigned (extRes pte) <> 0).
    { destruct (Z.eq_dec (bv_unsigned (extN pte)) 0) as [Hn|Hn]; [|left; exact Hn].
      destruct (Z.eq_dec (bv_unsigned (extPBMT pte)) 0) as [Hp|Hp]; [|right; left; exact Hp].
      destruct (Z.eq_dec (bv_unsigned (extRSW pte)) 0) as [Hr|Hr]; [|right; right; left; exact Hr].
      destruct (Z.eq_dec (bv_unsigned (extRes pte)) 0) as [Hs|Hs]; [|right; right; right; exact Hs].
      assert (Hz : bv_unsigned (ext_of pte) = 0).
      { rewrite ext_decomp. rewrite Hn, Hp, Hr, Hs. ring. }
      exfalso. apply Hneg. exact Hz. }
    unfold ext_bad.
    destruct Hsome as [Hn|[Hp|[Hr|Hs]]].
    + assert (Hnz : neq_vec (extN pte) (zeros' 1) = true).
      { apply neq_vec_zero_iff. exact Hn. }
      rewrite Hnz. repeat rewrite orb_true_r. reflexivity.
    + assert (Hpz : neq_vec (extPBMT pte) (zeros' 2) = true).
      { apply neq_vec_zero_iff. exact Hp. }
      rewrite Hpz. repeat rewrite orb_true_r. reflexivity.
    + assert (Hrz : neq_vec (extRSW pte) (zeros' 2) = true).
      { apply neq_vec_zero_iff. exact Hr. }
      rewrite Hrz. repeat rewrite orb_true_r. reflexivity.
    + assert (Hsz : neq_vec (extRes pte) (zeros' 5) = true).
      { apply neq_vec_zero_iff. exact Hs. }
      rewrite Hsz. repeat rewrite orb_true_r. reflexivity.
Qed.

Definition run_invalid (pte : bv 64) : bool :=
  negb (pte_V pte) ||
  (negb (pte_R pte) && (pte_W pte && negb (pte_X pte))) ||
  (negb (pte_R pte) && (pte_W pte && pte_X pte)) ||
  (Sail.pte_is_non_leaf (pte_flags_of_word64 pte) &&
    (pte_A pte || pte_D pte || pte_U pte ||
     neq_vec (MachineWord.update_slice (ext_of pte) 5 (MachineWord.zeros 2))
       (MachineWord.zeros 10))) ||
  neq_vec (extN pte) (zeros' 1) ||
  neq_vec (extPBMT pte) (zeros' 2) ||
  neq_vec (extRSW pte) (zeros' 2) ||
  neq_vec (extRes pte) (zeros' 5).

Lemma reserved_true_ext_zero (pte : bv 64)
  (H : pte_reserved_zero pte = true) : ext_of pte = zeros' 10.
Proof.
  rewrite pte_reserved_zero_eq_sail_ext in H.
  apply bool_decide_eq_true in H.
  apply (proj2 (bv_eq_zero 10 (ext_of pte))). exact H.
Qed.

Lemma update_zeros : MachineWord.update_slice (zeros' 10) 5 (zeros' 2) = zeros' 10.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma ext_bad_false_update_zero (pte : bv 64) (H : ext_bad pte = false) :
  MachineWord.update_slice (ext_of pte) 5 (MachineWord.zeros 2) = zeros' 10.
Proof.
  assert (Hr : pte_reserved_zero pte = true).
  { rewrite pte_reserved_zero_eq_sail_ext.
    rewrite ext_bad_eq_reserved in H.
    apply Bool.negb_false_iff in H. exact H. }
  rewrite (reserved_true_ext_zero pte Hr).
  apply update_zeros.
Qed.

Definition raw_invalid (pte : bv 64) : bool :=
  negb (pte_V pte) ||
  (negb (pte_R pte) && (pte_W pte && negb (pte_X pte))) ||
  (negb (pte_R pte) && (pte_W pte && pte_X pte)) ||
  (Sail.pte_is_non_leaf (pte_flags_of_word64 pte) &&
    (pte_A pte || pte_D pte || pte_U pte ||
     neq_vec (MachineWord.update_slice (ext_of pte) 5 (MachineWord.zeros 2))
       (MachineWord.zeros 10))) ||
  ext_bad pte.

Lemma eq_vec_same {n : Z} (x : mword n) : eq_vec x x = true.
Proof. apply eq_vec_true_iff. reflexivity. Qed.
Lemma neq_vec_same {n : Z} (x : mword n) : neq_vec x x = false.
Proof. unfold neq_vec. rewrite eq_vec_same. reflexivity. Qed.

Lemma run_invalid_eq_raw (pte : bv 64) : run_invalid pte = raw_invalid pte.
Proof. unfold run_invalid, raw_invalid, ext_bad. repeat rewrite <- orb_assoc. reflexivity. Qed.

Lemma raw_eq_core (pte : bv 64) :
  raw_invalid pte = sail_invalid_profile_core pte.
Proof.
  unfold raw_invalid, sail_invalid_profile_core.
  rewrite ext_bad_eq_reserved.
  destruct (negb (pte_reserved_zero pte)) eqn:Ee.
  - repeat rewrite orb_true_r. reflexivity.
  - assert (Hbad : ext_bad pte = false).
    { rewrite ext_bad_eq_reserved. exact Ee. }
    rewrite (ext_bad_false_update_zero pte Hbad).
    rewrite neq_vec_same.
    rewrite sail_non_leaf_eq.
    destruct (pte_R pte), (pte_W pte), (pte_X pte); cbn; repeat rewrite orb_false_r; repeat rewrite orb_true_r; reflexivity.
Qed.


(** Direct branch facts for the two actual register reads used by
    [pte_is_invalid] at S_Stage.  These do not assume any validity decision;
    they only unfold the real menvcfg gate under the profile hypotheses. *)
Lemma sse_gate_zero (s : ST.regstate)
    (Hsse : Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0)) :
  eq_vec (Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s))
    (MachineWord.N_to_word 1 (0 + 0)) = true.
Proof. rewrite Hsse. reflexivity. Qed.

Lemma pbmt_gate_zero (s : ST.regstate)
    (Hpbmt : Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0)) :
  eq_vec (Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s))
    (MachineWord.N_to_word 1 (0 + 0)) = true.
Proof. rewrite Hpbmt. reflexivity. Qed.

(** ** Run-level agreement (conditional on the actual generated body)

    The pure formula [run_invalid] is the boolean decision tree of the
    generated [Sail.pte_is_invalid] after the profile gates and after the two
    monadic environment reads (SSE and PBMTE) are fixed.  The lemma below
    composes it with [raw_eq_core] without assuming the *validity decision*:
    the premise is only that the actual generated run reached the transcribed
    body [run_invalid].  This is the explicit-run fallback requested when the
    full monadic symbolic execution is kept out of this file. *)

Lemma sail_invalid_profile_run_agrees
    (pte : bv 64) (s : ST.regstate)
    (Hsse : Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0))
    (Hpbmt : Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s)
              = MachineWord.N_to_word 1 (0 + 0))
    (Hrun : exists tr,
      run_sail 40 (with_registers reject_effects)
        (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage) s
      = inl (run_invalid pte, s, tr)) :
  exists tr,
    run_sail 40 (with_registers reject_effects)
      (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage) s
    = inl (sail_invalid_profile_core pte, s, tr).
Proof.
  destruct Hrun as [tr Htr]. exists tr.
  rewrite Htr, run_invalid_eq_raw, raw_eq_core. reflexivity.
Qed.

End Sv39EquivValidityRun.
