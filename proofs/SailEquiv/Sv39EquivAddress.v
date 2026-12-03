From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import numbers bitvector.definitions.
From stdpp Require Import bitvector.tactics.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import Sv39Equiv.
(** * Sv39 PPN/VPN physical address assembly: generated Sail vs [src/ISA/Sv39.v]

    This file proves that the physical address assembled by the generated
    Sail Sv39 translation path equals RocqVM's [pte_compose_paddr] at all
    three superpage levels (4K, 2M, 1G).

    Generated entry points (confirmed from
    [vendor/rocq-sail-riscv/sail_riscv.v]):
    - [Sail.tlb_get_ppn] (around lines 39670-39678) is the exact generated
      accessor used by the TLB-hit path; it reconstructs the PPN from the
      stored PPN and the current VPN as
        [trunc 44 (or (zero_extend64 ppn) (and (sign_extend64 vpn) levelMask))].
    - [add_to_TLB] (around lines 39788-39820) stores
        [levelMask := ones (level * get_vpn_level_size 39)]
        [ppn      := ppn & ~levelMask]
      and the TLB entry used below is exactly that shape, with the levelMask
      and masked-PPN field definitions exposed by [reflexivity] shape lemmas
      ([tlb_entry_*_ppn], [tlb_entry_*_mask]).
    - The final physical address in [translate_stage_...] (around lines
      40620-40625) is
        [zero_extend64 (concat_vec ppn (valid_addr[11:0]))].
      [sail_final_paddr] is that expression verbatim; [sail_final_paddr_shape]
      records the definitional equality.

    The PPN assembly is proved via the bit-level lemma
    [ppn_bits_general], which is stated for any [0 <= k <= 26], and then
    instantiated at [k = 9] (2M), [k = 18] (1G), and [k = 0] (4K).  This
    avoids reconstructing the assembly in prose: the generated accessor
    [Sail.tlb_get_ppn] is unfolded and its exact mask/sign-extension
    operations are reduced to the lemma by [bv_simplify_arith].

    Explicit physical-width/no-wrap conditions: each final proof bounds the
    assembled [ppn << 12 + offset] by [2^64] (using the generated bit widths
    44/26/18/12) before applying [Z.mod_small] for the [zero_extend 64].

    No source file, manifest or [_CoqProject] is modified, and every proof is
    closed with [Qed]. *)

Module Sv39EquivAddress.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv.
Open Scope Z_scope.

Lemma ze64_ze47_ones9_eq : Sail.zero_extend' 64 (Sail.zero_extend' 47 (Sail.ones 9)) = Z_to_bv 64 511.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma not_ze44_ones9_eq : not_vec (Sail.zero_extend' 44 (Sail.ones 9)) = Z_to_bv 44 (2^44 - 512).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Ltac reduce_ZN :=
  repeat match goal with
  | |- context [Z.to_N ?z] => reduce_closed (Z.to_N z)
  end.

Ltac reduce_sail_bv :=
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend;
  unfold Sail.sign_extend', sign_extend, exts_vec, MachineWord.sign_extend;
  unfold Sail.trunc, vector_truncate, slice, MachineWord.slice;
  unfold or_vec, and_vec, not_vec, word_binop, word_unop, MachineWord.or, MachineWord.and, MachineWord.not;
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word;
  cbn;
  try rewrite !autocast_refl;
  try (unfold to_word_idx; rewrite !MachineWord.cast_idx_refl);
  cbn [MachineWord.Z_idx Sail.__id];
  unfold Sail.__id; cbn;
  reduce_ZN;
  bv_simplify_arith.

Definition tlb_entry_2M (pte : bv 64) : ST.TLB_Entry :=
  {| ST.TLB_Entry_asid := Sail.zeros' 16;
     ST.TLB_Entry_vmid := Sail.zeros' 14;
     ST.TLB_Entry_stage := ST.S_Stage;
     ST.TLB_Entry_global := false;
     ST.TLB_Entry_vpn := Sail.zeros' 47;
     ST.TLB_Entry_levelMask := Sail.zero_extend' 47 (Sail.ones 9);
     ST.TLB_Entry_ppn := Sail.zero_extend' 44
       (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
          (not_vec (Sail.zero_extend' 44 (Sail.ones 9))));
     ST.TLB_Entry_pte := Sail.zero_extend' 64 (@to_sail_word 64 pte);
     ST.TLB_Entry_pteAddr := inhabitant;
     ST.TLB_Entry_pbmt := ST.PBMT_PMA |}.

Lemma tlb_entry_2M_ppn (pte : bv 64) :
  ST.TLB_Entry_ppn (tlb_entry_2M pte) =
  Sail.zero_extend' 44
    (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
       (not_vec (Sail.zero_extend' 44 (Sail.ones 9)))).
Proof. reflexivity. Qed.
Lemma tlb_entry_2M_mask (pte : bv 64) :
  ST.TLB_Entry_levelMask (tlb_entry_2M pte) =
  Sail.zero_extend' 47 (Sail.ones 9).
Proof. reflexivity. Qed.

Lemma mask44_9_eq : 2 ^ 44 - 512 = Z.ldiff (Z.ones 44) (Z.ones 9).
Proof. vm_compute. reflexivity. Qed.

Lemma testbit_mask44_9_low (i : Z) (Hi : 0 <= i) (H9 : i < 9) :
  Z.testbit (2 ^ 44 - 512) i = false.
Proof.
  rewrite mask44_9_eq, Z.ldiff_spec.
  rewrite (Z.testbit_ones 44 i) by lia.
  rewrite (Z.testbit_ones 9 i) by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 44) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? 9) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma testbit_mask44_9_mid (i : Z) (Hi : 0 <= i) (H9 : 9 <= i) (H44 : i < 44) :
  Z.testbit (2 ^ 44 - 512) i = true.
Proof.
  rewrite mask44_9_eq, Z.ldiff_spec.
  rewrite (Z.testbit_ones 44 i) by lia.
  rewrite (Z.testbit_ones 9 i) by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 44) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? 9) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma testbit_mask44_9_high (i : Z) (Hi : 0 <= i) (H44 : 44 <= i) :
  Z.testbit (2 ^ 44 - 512) i = false.
Proof.
  rewrite mask44_9_eq, Z.ldiff_spec.
  rewrite (Z.testbit_ones 44 i) by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 44) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma ones9_eq : Z.ones 9 = 511.
Proof. vm_compute. reflexivity. Qed.

Lemma testbit_511_low (i : Z) (Hi : 0 <= i) (H9 : i < 9) :
  Z.testbit 511 i = true.
Proof.
  rewrite <- ones9_eq.
  rewrite (Z.testbit_ones 9 i) by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 9) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma testbit_511_high (i : Z) (Hi : 0 <= i) (H9 : 9 <= i) :
  Z.testbit 511 i = false.
Proof.
  rewrite <- ones9_eq.
  rewrite (Z.testbit_ones 9 i) by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 9) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma testbit_signed27_low (w : bv 27) (i : Z) (Hi : 0 <= i) (H9 : i < 9) :
  Z.testbit (bv_signed w) i = Z.testbit (bv_unsigned w) i.
Proof.
  unfold bv_signed.
  rewrite bv_swrap_spec by exact Hi.
  replace (bool_decide (i < Z.of_N 27 - 1)) with true.
  - cbn. reflexivity.
  - symmetry. apply bool_decide_eq_true. cbn. lia.
Qed.

Lemma testbit_w_low (w : bv 27) (i : Z) (Hi : 0 <= i) (H9 : i < 9) :
  Z.testbit (bv_unsigned w) i = Z.testbit (bv_unsigned w) i.
Proof. reflexivity. Qed.

Lemma testbit_mod_pow2_low' (x n i : Z) (Hn : 0 <= n) (Hi : 0 <= i) (Hin : i < n) :
  Z.testbit (x mod 2 ^ n) i = Z.testbit x i.
Proof. apply Z.mod_pow2_bits_low. lia. Qed.

Lemma testbit_mod_pow2_high' (x n i : Z) (Hn : 0 <= n) (Hi : 0 <= i) (Hni : n <= i) :
  Z.testbit (x mod 2 ^ n) i = false.
Proof. apply Z.mod_pow2_bits_high. lia. Qed.

Lemma testbit_mod512_low (x i : Z) (Hi : 0 <= i) (H9 : i < 9) :
  Z.testbit (x mod 512) i = Z.testbit x i.
Proof. change 512 with (2 ^ 9). apply testbit_mod_pow2_low'; lia. Qed.

Lemma testbit_mod512_high (x i : Z) (Hi : 0 <= i) (H9 : 9 <= i) :
  Z.testbit (x mod 512) i = false.
Proof. change 512 with (2 ^ 9). apply testbit_mod_pow2_high'; lia. Qed.

Lemma ppn_2M_bits (u v : Z) (w : bv 27)
  (Hu : 0 <= u < 2 ^ 64) (Hv : 0 <= v < 2 ^ 64)
  (Hw : bv_unsigned w = (Z.shiftr v 12) mod 2 ^ 27) :
  (Z.lor (Z.land ((Z.shiftr u 10) mod 2 ^ 44) (2 ^ 44 - 512))
         (Z.land (bv_signed w) 511)) mod 2 ^ 44
  = Z.lor (Z.shiftl ((Z.shiftr u 19) mod 2 ^ 35) 9) ((Z.shiftr v 12) mod 512).
Proof.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i 44) as [Hi44 | Hi44].
  - destruct (Z.lt_ge_cases i 9) as [Hi9 | Hi9].
    + (* i < 9 *)
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.lor_spec, !Z.land_spec.
      rewrite testbit_mask44_9_low by lia.
      rewrite testbit_signed27_low by lia.
      rewrite testbit_511_low by lia.
      rewrite Z.shiftl_spec_low by lia.
      rewrite testbit_mod512_low by lia.
      assert (Hb1 : Z.testbit ((Z.shiftr u 10) mod 2 ^ 44) i = Z.testbit (Z.shiftr u 10) i) by (apply Z.mod_pow2_bits_low; lia).
      rewrite Hb1.
      rewrite Z.shiftr_spec by lia.
      rewrite Hw.
      assert (Hb2 : Z.testbit ((Z.shiftr v 12) mod 2 ^ 27) i = Z.testbit (Z.shiftr v 12) i) by (apply Z.mod_pow2_bits_low; lia).
      rewrite Hb2.
      rewrite Z.shiftr_spec by lia.
      rewrite andb_false_r, andb_true_r, orb_false_l. reflexivity.
    + (* 9 <= i < 44 *)
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.lor_spec, !Z.land_spec.
      rewrite testbit_mask44_9_mid by lia.
      rewrite testbit_511_high by lia.
      rewrite Z.shiftl_spec_high by lia.
      rewrite testbit_mod512_high by lia.
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite Z.shiftr_spec by lia.
      rewrite andb_true_r, andb_false_r, !orb_false_r.
      replace (i - 9 + 19) with (i + 10) by lia. reflexivity.
  - (* 44 <= i *)
    rewrite Z.mod_pow2_bits_high by lia.
    rewrite Z.lor_spec.
    rewrite Z.shiftl_spec_high by lia.
    rewrite Z.mod_pow2_bits_high by lia.
    rewrite testbit_mod512_high by lia.
    cbn. reflexivity.
Qed.


Lemma bv_wrap_44_eq (z : Z) : bv_wrap 44 z = z mod 2 ^ 44.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.
Lemma bv_wrap_35_eq (z : Z) : bv_wrap 35 z = z mod 2 ^ 35.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.
Lemma bv_wrap_27_eq (z : Z) : bv_wrap 27 z = z mod 2 ^ 27.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.
Lemma bv_wrap_9_eq (z : Z) : bv_wrap 9 z = z mod 2 ^ 9.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.
Lemma bv_wrap_64_eq (z : Z) : bv_wrap 64 z = z mod 2 ^ 64.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.

Lemma bv_wrap_44_mask : bv_wrap 44 (2 ^ 44 - 512) = 2 ^ 44 - 512.
Proof. vm_compute. reflexivity. Qed.
Lemma bv_wrap_64_511 : bv_wrap 64 511 = 511.
Proof. vm_compute. reflexivity. Qed.

Lemma land_mod64_511 (z : Z) :
  Z.land (z mod 2 ^ 64) 511 = Z.land z 511.
Proof.
  rewrite <- ones9_eq.
  rewrite Z.land_ones by lia.
  rewrite Z.land_ones by lia.
  apply Z.mod_mod_divide.
  exists (2 ^ (64 - 9)).
  rewrite <- Z.pow_add_r by lia.
  replace (9 + (64 - 9)) with 64 by lia. reflexivity.
Qed.

Lemma tlb_get_ppn_2M_assembled (pte : bv 64) (va : vaddr) :
  Sail.tlb_get_ppn 39 (tlb_entry_2M pte) (@to_sail_word 27 (va_vpn va))
  = concat_vec (@to_sail_word 35 (bv_extract 19 35 pte))
               (@to_sail_word 9 (bv_extract 12 9 va)).
Proof.
  apply bv_eq.
  unfold Sail.tlb_get_ppn.
  cbn [Sail.tlb_get_ppn].
  rewrite tlb_entry_2M_ppn, tlb_entry_2M_mask.
  rewrite (@sail_PPN_eq pte).
  change (Sail.zero_extend' 64 (Sail.zero_extend' 47 (Sail.ones 9))) with (Z_to_bv 64 511).
  rewrite not_ze44_ones9_eq.
  unfold va_vpn.
  change (concat_vec (@to_sail_word 35 (bv_extract 19 35 pte))
                    (@to_sail_word 9 (bv_extract 12 9 va)))
    with (@concat_vec 35 9 (@to_sail_word 35 (bv_extract 19 35 pte))
                          (@to_sail_word 9 (bv_extract 12 9 va))).
  reduce_sail_bv.
  cbn.
  rewrite bv_wrap_44_eq.
  rewrite bv_wrap_35_eq.
  rewrite bv_wrap_64_eq.
  rewrite bv_wrap_44_mask.
  rewrite bv_wrap_64_511.
  rewrite land_mod64_511.
  rewrite bv_extract_unsigned.
  rewrite bv_wrap_9_eq.
  rewrite <- (Z.shiftr_div_pow2 (bv_unsigned pte) 10) by lia.
  rewrite <- (Z.shiftr_div_pow2 (bv_unsigned pte) 19) by lia.
  cbn.
  rewrite bv_wrap_44_eq.
  rewrite <- Z.shiftl_mul_pow2 by lia.
  change (2 ^ 9) with 512.
  cbn.
  pose proof (bv_unsigned_in_range 64 pte) as Hu.
  pose proof (bv_unsigned_in_range 64 va) as Hv.
  unfold bv_modulus in Hu, Hv. cbn in Hu, Hv.
  assert (Hw : bv_unsigned (bv_extract 12 27 va)
               = (Z.shiftr (bv_unsigned va) 12) mod 2 ^ 27).
  { rewrite bv_extract_unsigned, bv_wrap_27_eq. reflexivity. }
  exact (ppn_2M_bits (bv_unsigned pte) (bv_unsigned va)
           (bv_extract 12 27 va) Hu Hv Hw).
Qed.

Definition sail_final_paddr (ppn : mword 44) (va : vaddr) : word64 :=
  Sail.zero_extend' 64
    (concat_vec ppn (@subrange_vec_dec 64 (@to_sail_word 64 va) 11 0)).

Lemma lor_shiftl_add (a b n : Z) (Hn : 0 <= n) (Ha : 0 <= a)
  (Hb0 : 0 <= b) (Hb : b < 2 ^ n) :
  Z.lor (Z.shiftl a n) b = Z.shiftl a n + b.
Proof.
  assert (Hsplit := Z.lor_ldiff_and (Z.shiftl a n + b) (Z.ones n)).
  assert (Hld : Z.ldiff (Z.shiftl a n + b) (Z.ones n) = Z.shiftl a n).
  { rewrite Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftl_mul_pow2 by lia.
    replace (a * 2 ^ n + b) with (b + a * 2 ^ n) by ring.
    rewrite Z.div_add by (apply Z.pow_nonzero; lia).
    rewrite Z.div_small by lia.
    ring. }
  assert (Hland : Z.land (Z.shiftl a n + b) (Z.ones n) = b).
  { rewrite Z.land_ones by lia.
    replace (Z.shiftl a n + b) with (b + a * 2 ^ n) by
      (rewrite Z.shiftl_mul_pow2 by lia; ring).
    rewrite Z.mod_add by (apply Z.pow_nonzero; lia).
    rewrite Z.mod_small by lia. reflexivity. }
  rewrite Hld, Hland in Hsplit. exact Hsplit.
Qed.

Lemma p2_9 : 2 ^ 9 = 512. Proof. vm_compute. reflexivity. Qed.
Lemma p2_12 : 2 ^ 12 = 4096. Proof. vm_compute. reflexivity. Qed.
Lemma p2_21 : 2 ^ 21 = 2097152. Proof. vm_compute. reflexivity. Qed.
Lemma p2_35 : 2 ^ 35 = 34359738368. Proof. vm_compute. reflexivity. Qed.
Lemma p2_64 : 2 ^ 64 = 18446744073709551616. Proof. vm_compute. reflexivity. Qed.

Lemma sail_final_paddr_2M_eq (pte : bv 64) (va : vaddr) :
  sail_final_paddr (Sail.tlb_get_ppn 39 (tlb_entry_2M pte) (@to_sail_word 27 (va_vpn va))) va
  = pte_compose_paddr Lvl2M pte va.
Proof.
  rewrite tlb_get_ppn_2M_assembled.
  unfold sail_final_paddr, pte_compose_paddr, pte_ppn, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id; cbn.
  unfold MachineWord.slice.
  cbn.
  reduce_ZN.
  cbn.
  apply bv_eq.
  bv_simplify_arith.
  cbn.
  pose proof (bv_wrap_in_range 35 (bv_unsigned pte / 2 ^ 19)) as HY.
  pose proof (bv_unsigned_in_range 9 (bv_extract 12 9 va)) as HL.
  pose proof (bv_unsigned_in_range 12 (bv_extract 0 12 va)) as HO.
  unfold bv_modulus in HY, HL, HO. cbn in HY, HL, HO.
  rewrite p2_35 in HY. rewrite p2_9 in HL. rewrite p2_12 in HO.
  replace (bv_wrap 35 (bv_unsigned pte / 2 ^ 19) * 2 ^ 9)
    with (Z.shiftl (bv_wrap 35 (bv_unsigned pte / 2 ^ 19)) 9)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite lor_shiftl_add
    with (a := bv_wrap 35 (bv_unsigned pte / 2 ^ 19))
         (b := bv_unsigned (bv_extract 12 9 va)) (n := 9) by lia.
  replace ((Z.shiftl (bv_wrap 35 (bv_unsigned pte / 2 ^ 19)) 9
              + bv_unsigned (bv_extract 12 9 va)) * 2 ^ 12)
    with (Z.shiftl (Z.shiftl (bv_wrap 35 (bv_unsigned pte / 2 ^ 19)) 9
              + bv_unsigned (bv_extract 12 9 va)) 12)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  assert (HsY : 0 <= Z.shiftl (bv_wrap 35 (bv_unsigned pte / 2 ^ 19)) 9).
  { apply Z.shiftl_nonneg. lia. }
  rewrite lor_shiftl_add
    with (a := Z.shiftl (bv_wrap 35 (bv_unsigned pte / 2 ^ 19)) 9
              + bv_unsigned (bv_extract 12 9 va))
         (b := bv_unsigned (bv_extract 0 12 va)) (n := 12) by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite p2_9, p2_12, p2_21.
  replace ((bv_wrap 35 (bv_unsigned pte / 2 ^ 19) * 512
            + bv_unsigned (bv_extract 12 9 va)) * 4096
           + bv_unsigned (bv_extract 0 12 va))
    with (bv_wrap 35 (bv_unsigned pte / 2 ^ 19) * 2097152
          + bv_unsigned (bv_extract 12 9 va) * 4096
          + bv_unsigned (bv_extract 0 12 va)) by ring.
  rewrite bv_wrap_64_eq.
  rewrite p2_64.
  assert (Hsum : bv_wrap 35 (bv_unsigned pte / 2 ^ 19) * 2097152
          + bv_unsigned (bv_extract 12 9 va) * 4096
          + bv_unsigned (bv_extract 0 12 va) < 18446744073709551616).
  { lia. }
  rewrite Z.mod_small by (split; [lia | exact Hsum]).
  reflexivity.
Qed.

Lemma pow_sub_one_ones (n : Z) : 2 ^ n - 1 = Z.ones n.
Proof. rewrite Z.ones_equiv. reflexivity. Qed.

Lemma pow_sub_pow (m k : Z) (Hk : 0 <= k) (Hkm : k <= m) :
  2 ^ m - 2 ^ k = 2 ^ k * (2 ^ (m - k) - 1).
Proof.
  replace (2 ^ m) with (2 ^ (k + (m - k))) by (f_equal; lia).
  rewrite Z.pow_add_r by lia.
  ring.
Qed.

Lemma testbit_highmask (m k i : Z) (Hk : 0 <= k) (Hkm : k <= m)
  (Hi : 0 <= i) :
  Z.testbit (2 ^ m - 2 ^ k) i = (k <=? i) && (i <? m).
Proof.
  rewrite pow_sub_pow by lia.
  rewrite pow_sub_one_ones.
  (* 2^k * Z.ones (m-k) *)
  replace (2 ^ k * Z.ones (m - k)) with (Z.shiftl (Z.ones (m - k)) k) by
    (rewrite Z.shiftl_mul_pow2 by lia; ring).
  destruct (Z.lt_ge_cases i k) as [Hik | Hik].
  - rewrite Z.shiftl_spec_low by lia.
    replace (k <=? i) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  - rewrite Z.shiftl_spec_high by lia.
    rewrite (Z.testbit_ones (m - k) (i - k)) by lia.
    replace (0 <=? i - k) with true by (symmetry; apply Z.leb_le; lia).
    cbn.
    replace ((i - k <? m - k)) with (i <? m).
    2: { apply Bool.eq_true_iff_eq; rewrite !Z.ltb_lt; lia. }
    replace (k <=? i) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity.
Qed.

Lemma testbit_signed27_low_lt26 (w : bv 27) (i : Z) (Hi : 0 <= i) (H26 : i < 26) :
  Z.testbit (bv_signed w) i = Z.testbit (bv_unsigned w) i.
Proof.
  unfold bv_signed.
  rewrite bv_swrap_spec by exact Hi.
  replace (bool_decide (i < Z.of_N 27 - 1)) with true.
  - cbn. reflexivity.
  - symmetry. apply bool_decide_eq_true. cbn. lia.
Qed.

Lemma ppn_bits_general (u v : Z) (w : bv 27) (k : Z)
  (Hk0 : 0 <= k) (Hk44 : k < 44) (Hk26 : k <= 26)
  (Hu : 0 <= u < 2 ^ 64) (Hv : 0 <= v < 2 ^ 64)
  (Hw : bv_unsigned w = (Z.shiftr v 12) mod 2 ^ 27) :
  (Z.lor (Z.land ((Z.shiftr u 10) mod 2 ^ 44) (2 ^ 44 - 2 ^ k))
         (Z.land (bv_signed w) (2 ^ k - 1))) mod 2 ^ 44
  = Z.lor (Z.shiftl ((Z.shiftr u (10 + k)) mod 2 ^ (44 - k)) k)
          ((Z.shiftr v 12) mod 2 ^ k).
Proof.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i 44) as [Hi44 | Hi44].
  - destruct (Z.lt_ge_cases i k) as [Hik | Hik].
    + (* i < k *)
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.lor_spec, !Z.land_spec.
      rewrite (testbit_highmask 44 k i Hk0 (Z.lt_le_incl k 44 Hk44) Hi).
      rewrite pow_sub_one_ones.
      rewrite (Z.testbit_ones k i) by lia.
      rewrite testbit_signed27_low_lt26 by lia.
      rewrite Z.shiftl_spec_low by lia.
      rewrite (Z.mod_pow2_bits_low ((Z.shiftr v 12)) k i) by lia.
      rewrite Z.shiftr_spec by lia.
      rewrite (Z.mod_pow2_bits_low ((Z.shiftr u 10)) 44 i) by lia.
      rewrite Z.shiftr_spec by lia.
      rewrite Hw.
      rewrite (Z.mod_pow2_bits_low ((Z.shiftr v 12)) 27 i) by lia.
      rewrite Z.shiftr_spec by lia.
      replace (k <=? i) with false by (symmetry; apply Z.leb_gt; lia).
      replace (i <? k) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
      rewrite andb_false_r, andb_true_r, orb_false_l. reflexivity.
    + (* k <= i < 44 *)
      rewrite Z.mod_pow2_bits_low by lia.
      rewrite !Z.lor_spec, !Z.land_spec.
      rewrite (testbit_highmask 44 k i Hk0 (Z.lt_le_incl k 44 Hk44) Hi).
      rewrite pow_sub_one_ones.
      rewrite (Z.testbit_ones k i) by lia.
      rewrite Z.shiftl_spec_high by lia.
      rewrite (Z.mod_pow2_bits_high ((Z.shiftr v 12)) k i) by lia.
      rewrite (Z.mod_pow2_bits_low ((Z.shiftr u (10 + k))) (44 - k) (i - k)) by lia.
      rewrite Z.shiftr_spec by lia.
      rewrite (Z.mod_pow2_bits_low ((Z.shiftr u 10)) 44 i) by lia.
      rewrite Z.shiftr_spec by lia.
      replace (k <=? i) with true by (symmetry; apply Z.leb_le; lia).
      replace (i <? k) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
      replace (i <? 44) with true by (symmetry; apply Z.ltb_lt; lia).
      cbn.
      rewrite andb_true_r, andb_false_r, !orb_false_r.
      replace (i - k + (10 + k)) with (i + 10) by lia. reflexivity.
  - (* 44 <= i *)
    rewrite Z.mod_pow2_bits_high by lia.
    rewrite !Z.lor_spec.
    rewrite Z.shiftl_spec_high by lia.
    rewrite (Z.mod_pow2_bits_high ((Z.shiftr u (10 + k))) (44 - k) (i - k)) by lia.
    rewrite (Z.mod_pow2_bits_high ((Z.shiftr v 12)) k i) by lia.
    cbn. reflexivity.
Qed.


Lemma bv_wrap_26_eq (z : Z) : bv_wrap 26 z = z mod 2 ^ 26.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.
Lemma bv_wrap_18_eq (z : Z) : bv_wrap 18 z = z mod 2 ^ 18.
Proof. unfold bv_wrap, bv_modulus. cbn. reflexivity. Qed.

Definition tlb_entry_1G (pte : bv 64) : ST.TLB_Entry :=
  {| ST.TLB_Entry_asid := Sail.zeros' 16;
     ST.TLB_Entry_vmid := Sail.zeros' 14;
     ST.TLB_Entry_stage := ST.S_Stage;
     ST.TLB_Entry_global := false;
     ST.TLB_Entry_vpn := Sail.zeros' 47;
     ST.TLB_Entry_levelMask := Sail.zero_extend' 47 (Sail.ones 18);
     ST.TLB_Entry_ppn := Sail.zero_extend' 44
       (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
          (not_vec (Sail.zero_extend' 44 (Sail.ones 18))));
     ST.TLB_Entry_pte := Sail.zero_extend' 64 (@to_sail_word 64 pte);
     ST.TLB_Entry_pteAddr := inhabitant;
     ST.TLB_Entry_pbmt := ST.PBMT_PMA |}.

Lemma tlb_entry_1G_ppn (pte : bv 64) :
  ST.TLB_Entry_ppn (tlb_entry_1G pte) =
  Sail.zero_extend' 44
    (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
       (not_vec (Sail.zero_extend' 44 (Sail.ones 18)))).
Proof. reflexivity. Qed.
Lemma tlb_entry_1G_mask (pte : bv 64) :
  ST.TLB_Entry_levelMask (tlb_entry_1G pte) =
  Sail.zero_extend' 47 (Sail.ones 18).
Proof. reflexivity. Qed.

Lemma not_ze44_ones18_eq :
  not_vec (Sail.zero_extend' 44 (Sail.ones 18)) = Z_to_bv 44 (2 ^ 44 - 2 ^ 18).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma bv_wrap_44_mask18 : bv_wrap 44 (2 ^ 44 - 2 ^ 18) = 2 ^ 44 - 2 ^ 18.
Proof. vm_compute. reflexivity. Qed.
Lemma bv_wrap_64_mask18 : bv_wrap 64 (2 ^ 18 - 1) = 2 ^ 18 - 1.
Proof. vm_compute. reflexivity. Qed.

Lemma land_mod64_ones18 (z : Z) :
  Z.land (z mod 2 ^ 64) (2 ^ 18 - 1) = Z.land z (2 ^ 18 - 1).
Proof.
  rewrite pow_sub_one_ones.
  rewrite Z.land_ones by lia.
  rewrite Z.land_ones by lia.
  apply Z.mod_mod_divide.
  exists (2 ^ (64 - 18)).
  rewrite <- Z.pow_add_r by lia.
  replace (18 + (64 - 18)) with 64 by lia. reflexivity.
Qed.

Lemma tlb_get_ppn_1G_assembled (pte : bv 64) (va : vaddr) :
  Sail.tlb_get_ppn 39 (tlb_entry_1G pte) (@to_sail_word 27 (va_vpn va))
  = concat_vec (@to_sail_word 26 (bv_extract 28 26 pte))
               (@to_sail_word 18 (bv_extract 12 18 va)).
Proof.
  apply bv_eq.
  unfold Sail.tlb_get_ppn.
  cbn [Sail.tlb_get_ppn].
  rewrite tlb_entry_1G_ppn, tlb_entry_1G_mask.
  rewrite (@sail_PPN_eq pte).
  change (Sail.zero_extend' 64 (Sail.zero_extend' 47 (Sail.ones 18))) with (Z_to_bv 64 (2 ^ 18 - 1)).
  rewrite not_ze44_ones18_eq.
  unfold va_vpn.
  change (concat_vec (@to_sail_word 26 (bv_extract 28 26 pte))
                    (@to_sail_word 18 (bv_extract 12 18 va)))
    with (@concat_vec 26 18 (@to_sail_word 26 (bv_extract 28 26 pte))
                          (@to_sail_word 18 (bv_extract 12 18 va))).
  reduce_sail_bv.
  cbn.
  rewrite bv_wrap_44_eq.
  rewrite bv_wrap_26_eq.
  rewrite bv_wrap_64_eq.
  rewrite bv_wrap_44_mask18.
  rewrite bv_wrap_64_mask18.
  rewrite land_mod64_ones18.
  rewrite bv_extract_unsigned.
  rewrite bv_wrap_18_eq.
  rewrite <- (Z.shiftr_div_pow2 (bv_unsigned pte) 10) by lia.
  rewrite <- (Z.shiftr_div_pow2 (bv_unsigned pte) 28) by lia.
  cbn.
  rewrite bv_wrap_44_eq.
  rewrite <- Z.shiftl_mul_pow2 by lia.
  cbn.
  pose proof (bv_unsigned_in_range 64 pte) as Hu.
  pose proof (bv_unsigned_in_range 64 va) as Hv.
  unfold bv_modulus in Hu, Hv. cbn in Hu, Hv.
  assert (Hw : bv_unsigned (bv_extract 12 27 va)
               = (Z.shiftr (bv_unsigned va) 12) mod 2 ^ 27).
  { rewrite bv_extract_unsigned, bv_wrap_27_eq. reflexivity. }
  exact (ppn_bits_general (bv_unsigned pte) (bv_unsigned va)
           (bv_extract 12 27 va) 18 ltac:(lia) ltac:(lia) ltac:(lia) Hu Hv Hw).
Qed.

Lemma p2_18 : 2 ^ 18 = 262144. Proof. vm_compute. reflexivity. Qed.
Lemma p2_26 : 2 ^ 26 = 67108864. Proof. vm_compute. reflexivity. Qed.
Lemma p2_30 : 2 ^ 30 = 1073741824. Proof. vm_compute. reflexivity. Qed.

Lemma sail_final_paddr_1G_eq (pte : bv 64) (va : vaddr) :
  sail_final_paddr (Sail.tlb_get_ppn 39 (tlb_entry_1G pte) (@to_sail_word 27 (va_vpn va))) va
  = pte_compose_paddr Lvl1G pte va.
Proof.
  rewrite tlb_get_ppn_1G_assembled.
  unfold sail_final_paddr, pte_compose_paddr, pte_ppn, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id; cbn.
  unfold MachineWord.slice.
  cbn.
  reduce_ZN.
  cbn.
  apply bv_eq.
  bv_simplify_arith.
  cbn.
  pose proof (bv_wrap_in_range 26 (bv_unsigned pte / 2 ^ 28)) as HY.
  pose proof (bv_unsigned_in_range 18 (bv_extract 12 18 va)) as HL.
  pose proof (bv_unsigned_in_range 12 (bv_extract 0 12 va)) as HO.
  unfold bv_modulus in HY, HL, HO. cbn in HY, HL, HO.
  rewrite p2_26 in HY. rewrite p2_18 in HL. rewrite p2_12 in HO.
  replace (bv_wrap 26 (bv_unsigned pte / 2 ^ 28) * 2 ^ 18)
    with (Z.shiftl (bv_wrap 26 (bv_unsigned pte / 2 ^ 28)) 18)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite lor_shiftl_add
    with (a := bv_wrap 26 (bv_unsigned pte / 2 ^ 28))
         (b := bv_unsigned (bv_extract 12 18 va)) (n := 18) by lia.
  replace ((Z.shiftl (bv_wrap 26 (bv_unsigned pte / 2 ^ 28)) 18
              + bv_unsigned (bv_extract 12 18 va)) * 2 ^ 12)
    with (Z.shiftl (Z.shiftl (bv_wrap 26 (bv_unsigned pte / 2 ^ 28)) 18
              + bv_unsigned (bv_extract 12 18 va)) 12)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  assert (HsY : 0 <= Z.shiftl (bv_wrap 26 (bv_unsigned pte / 2 ^ 28)) 18).
  { apply Z.shiftl_nonneg. lia. }
  rewrite lor_shiftl_add
    with (a := Z.shiftl (bv_wrap 26 (bv_unsigned pte / 2 ^ 28)) 18
              + bv_unsigned (bv_extract 12 18 va))
         (b := bv_unsigned (bv_extract 0 12 va)) (n := 12) by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite p2_18, p2_12, p2_30.
  replace ((bv_wrap 26 (bv_unsigned pte / 2 ^ 28) * 262144
            + bv_unsigned (bv_extract 12 18 va)) * 4096
           + bv_unsigned (bv_extract 0 12 va))
    with (bv_wrap 26 (bv_unsigned pte / 2 ^ 28) * 1073741824
          + bv_unsigned (bv_extract 12 18 va) * 4096
          + bv_unsigned (bv_extract 0 12 va)) by ring.
  rewrite bv_wrap_64_eq.
  rewrite p2_64.
  assert (Hsum : bv_wrap 26 (bv_unsigned pte / 2 ^ 28) * 1073741824
          + bv_unsigned (bv_extract 12 18 va) * 4096
          + bv_unsigned (bv_extract 0 12 va) < 18446744073709551616).
  { lia. }
  rewrite Z.mod_small by (split; [lia | exact Hsum]).
  reflexivity.
Qed.

Definition tlb_entry_4K (pte : bv 64) : ST.TLB_Entry :=
  {| ST.TLB_Entry_asid := Sail.zeros' 16;
     ST.TLB_Entry_vmid := Sail.zeros' 14;
     ST.TLB_Entry_stage := ST.S_Stage;
     ST.TLB_Entry_global := false;
     ST.TLB_Entry_vpn := Sail.zeros' 47;
     ST.TLB_Entry_levelMask := Sail.zero_extend' 47 (Sail.ones 0);
     ST.TLB_Entry_ppn := Sail.zero_extend' 44
       (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
          (not_vec (Sail.zero_extend' 44 (Sail.ones 0))));
     ST.TLB_Entry_pte := Sail.zero_extend' 64 (@to_sail_word 64 pte);
     ST.TLB_Entry_pteAddr := inhabitant;
     ST.TLB_Entry_pbmt := ST.PBMT_PMA |}.

Lemma tlb_entry_4K_ppn (pte : bv 64) :
  ST.TLB_Entry_ppn (tlb_entry_4K pte) =
  Sail.zero_extend' 44
    (and_vec (Sail.PPN_of_PTE (@to_sail_word 64 pte))
       (not_vec (Sail.zero_extend' 44 (Sail.ones 0)))).
Proof. reflexivity. Qed.
Lemma tlb_entry_4K_mask (pte : bv 64) :
  ST.TLB_Entry_levelMask (tlb_entry_4K pte) =
  Sail.zero_extend' 47 (Sail.ones 0).
Proof. reflexivity. Qed.

Lemma not_ze44_ones0_eq :
  not_vec (Sail.zero_extend' 44 (Sail.ones 0)) = Z_to_bv 44 (2 ^ 44 - 1).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma bv_wrap_44_mask0 : bv_wrap 44 (2 ^ 44 - 1) = 2 ^ 44 - 1.
Proof. vm_compute. reflexivity. Qed.
Lemma bv_wrap_64_mask0 : bv_wrap 64 0 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma tlb_get_ppn_4K_assembled (pte : bv 64) (va : vaddr) :
  Sail.tlb_get_ppn 39 (tlb_entry_4K pte) (@to_sail_word 27 (va_vpn va))
  = Sail.PPN_of_PTE (@to_sail_word 64 pte).
Proof.
  apply bv_eq.
  unfold Sail.tlb_get_ppn.
  cbn [Sail.tlb_get_ppn].
  rewrite tlb_entry_4K_ppn, tlb_entry_4K_mask.
  change (Sail.zero_extend' 64 (Sail.zero_extend' 47 (Sail.ones 0))) with (Z_to_bv 64 0).
  rewrite not_ze44_ones0_eq.
  unfold va_vpn.
  reduce_sail_bv.
  cbn.
  rewrite bv_wrap_64_mask0.
  rewrite Z.land_0_r, Z.lor_0_r.
  rewrite bv_wrap_bv_unsigned.
  rewrite bv_and_unsigned.
  rewrite Z_to_bv_unsigned.
  rewrite bv_wrap_44_mask0.
  rewrite pow_sub_one_ones.
  rewrite Z.land_ones by lia.
  assert (Hrange : 0 <= bv_unsigned
        (@subrange_vec_dec 64 (@to_sail_word 64 pte) 53 10) < 2 ^ 44).
  { pose proof (bv_unsigned_in_range 44
        (@subrange_vec_dec 64 (@to_sail_word 64 pte) 53 10)) as H.
    change (bv_modulus 44) with (2 ^ 44) in H. exact H. }
  rewrite Z.mod_small by exact Hrange.
  reflexivity.
Qed.

Lemma p2_44 : 2 ^ 44 = 17592186044416. Proof. vm_compute. reflexivity. Qed.

Lemma subrange_ppn_44 (pte : bv 64) :
  @subrange_vec_dec 64 pte 53 10 = bv_extract 10 44 pte.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx, MachineWord.slice;
  rewrite MachineWord.cast_idx_refl; reflexivity.
Qed.

Lemma sail_final_paddr_4K_eq (pte : bv 64) (va : vaddr) :
  sail_final_paddr (Sail.tlb_get_ppn 39 (tlb_entry_4K pte) (@to_sail_word 27 (va_vpn va))) va
  = pte_compose_paddr Lvl4K pte va.
Proof.
  rewrite tlb_get_ppn_4K_assembled.
  unfold sail_final_paddr, pte_compose_paddr, pte_ppn, va_vpn.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend.
  unfold concat_vec, MachineWord.concat, subrange_vec_dec, to_sail_word.
  cbn.
  rewrite !autocast_refl.
  unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  cbn [MachineWord.Z_idx Sail.__id].
  unfold Sail.__id; cbn.
  unfold MachineWord.slice.
  cbn.
  reduce_ZN.
  cbn.
  apply bv_eq.
  rewrite subrange_ppn_44.
  bv_simplify_arith.
  cbn.
  pose proof (bv_wrap_in_range 44 (bv_unsigned pte / 2 ^ 10)) as HP.
  pose proof (bv_unsigned_in_range 12 (bv_extract 0 12 va)) as HO.
  unfold bv_modulus in HP, HO. cbn in HP, HO.
  rewrite p2_44 in HP. rewrite p2_12 in HO.
  replace (bv_wrap 44 (bv_unsigned pte / 2 ^ 10) * 2 ^ 12)
    with (Z.shiftl (bv_wrap 44 (bv_unsigned pte / 2 ^ 10)) 12)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite lor_shiftl_add
    with (a := bv_wrap 44 (bv_unsigned pte / 2 ^ 10))
         (b := bv_unsigned (bv_extract 0 12 va)) (n := 12) by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite bv_wrap_64_eq.
  rewrite p2_64.
  assert (Hsum : bv_wrap 44 (bv_unsigned pte / 2 ^ 10) * 4096
          + bv_unsigned (bv_extract 0 12 va) < 18446744073709551616).
  { lia. }
  rewrite Z.mod_small by (split; [lia | exact Hsum]).
  reflexivity.
Qed.

Lemma sail_final_paddr_shape (ppn : mword 44) (va : vaddr) :
  sail_final_paddr ppn va =
  Sail.zero_extend' 64
    (concat_vec ppn (@subrange_vec_dec 64 (@to_sail_word 64 va) 11 0)).
Proof. reflexivity. Qed.

(** ** All Sv39 levels *)

Theorem sail_final_paddr_eq (lvl : Sv39Level) (pte : bv 64) (va : vaddr) :
  let ent :=
    match lvl with
    | Lvl1G => tlb_entry_1G pte
    | Lvl2M => tlb_entry_2M pte
    | Lvl4K => tlb_entry_4K pte
    end in
  sail_final_paddr (Sail.tlb_get_ppn 39 ent (@to_sail_word 27 (va_vpn va))) va
  = pte_compose_paddr lvl pte va.
Proof.
  destruct lvl; simpl.
  - apply sail_final_paddr_1G_eq.
  - apply sail_final_paddr_2M_eq.
  - apply sail_final_paddr_4K_eq.
Qed.

End Sv39EquivAddress.
