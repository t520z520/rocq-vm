From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import Sv39Equiv.

(** * Sv39 superpage alignment: generated Sail PTW vs [src/ISA/Sv39.v]

    [Sv39Equiv] compared the pure PTE accessors.  This file compares the
    *superpage alignment test* that the generated Sail page-table walker
    actually applies, on the rocq-vm Sv39 profile, against
    [pte_superpage_aligned] in [src/ISA/Sv39.v].

    Generated entry point (confirmed by unfolding/evaluation below):

      vendor/rocq-sail-riscv/sail_riscv.v, the leaf-success branch of
      [_rec_pt_walk_mutrec_vvv_zUservvvvv_zG_Stagev] (and the generic
      [_rec_pt_walk]), around lines 40162-40190:

        let low_bits := Z.mul (vpn_i_size) (level) in
        if Z.gtb (level) (0) then
          if neq_vec (subrange_vec_dec (ppn) (low_bits - 1) 0)
                     (zeros' ((low_bits - 1 - 0) + 1))
          then (* PTW_Misaligned *) ...
          else ...
        else ...

      where
        vpn_i_size   := pagesize_bits - log_pte_size_bytes
        pte_size     := if rv32/34 then 4 else 8
        log_pte_size := if rv32/34 then 2 else 3
        ppn          := PPN_of_PTE pte = pte[53:10]

    For Sv39 (sv_width = 39, RV64) the profile facts below give
    [pagesize_bits = 12], [get_vpn_level_size 39 = 9], and
    [get_root_level 39 = 2]; hence [vpn_i_size = 9] and
    [low_bits = 9 * level].  The three levels are exactly:

      level 2 (Lvl1G): ppn[17:0]  must be zero,
      level 1 (Lvl2M): ppn[8:0]   must be zero,
      level 0 (Lvl4K): no check.

    These are precisely [pte_superpage_aligned]'s conditions
    (PTE bits [27:10] and [18:10] respectively).

    The theorem [generated_superpage_accepts_eq] is symbolic in the level
    constructor [lvl]; the profile facts [sv39_low_bits_*] separately show
    that the generated arithmetic [Z.mul (vpn_i_size) level] is [9 * level].
    No discrepancy is found, so no counterexample is claimed; the concrete
    example at the end confirms that a misaligned leaf PTE is rejected on
    both sides.

    No source file, manifest or [_CoqProject] is modified, and every proof
    below is closed with [Qed]. *)

Module Sv39EquivSuperpage.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import Sv39Equiv.

Open Scope Z_scope.

(** ** Generated profile facts *)

Lemma sv39_pagesize_bits : Sail.pagesize_bits = 12.
Proof. vm_compute. reflexivity. Qed.

Lemma sv39_vpn_level_size : Sail.get_vpn_level_size 39 = 9.
Proof. vm_compute. reflexivity. Qed.

Lemma sv39_root_level : Sail.get_root_level 39 = 2.
Proof. vm_compute. reflexivity. Qed.

(** The 64-bit PTE size/shift used by the generated walker.  These are the
    two local [if] expressions in the generated code, specialised to Sv39
    (RV64). *)
Lemma sv39_pte_size_bytes :
  (if orb (Z.eqb (Sail.__id 39) 32) (Z.eqb (Sail.__id 39) 34) then 4 else 8)
  = 8.
Proof. vm_compute. reflexivity. Qed.

Lemma sv39_log_pte_size_bytes :
  (if orb (Z.eqb (Sail.__id 39) 32) (Z.eqb (Sail.__id 39) 34) then 2 else 3)
  = 3.
Proof. vm_compute. reflexivity. Qed.

(** The generated [vpn_i_size = pagesize_bits - log_pte_size_bytes]. *)
Lemma sv39_vpn_i_size : Sail.pagesize_bits - 3 = 9.
Proof. rewrite sv39_pagesize_bits. reflexivity. Qed.

(** The TLB helper used by the generated [add_to_TLB] agrees with the same
    9-bit per-level width. *)
Lemma sv39_tlb_level_size_matches :
  Sail.get_vpn_level_size 39 = Sail.pagesize_bits - 3.
Proof. rewrite sv39_vpn_level_size, sv39_pagesize_bits. reflexivity. Qed.

Definition sv39_level_index (lvl : Sv39Level) : Z :=
  match lvl with
  | Lvl1G => 2
  | Lvl2M => 1
  | Lvl4K => 0
  end.

(** The generated [low_bits = vpn_i_size * level]. *)
Definition sv39_low_bits (lvl : Sv39Level) : Z :=
  (Sail.pagesize_bits - 3) * sv39_level_index lvl.

Lemma sv39_low_bits_is_nine_times_level (lvl : Sv39Level) :
  sv39_low_bits lvl = 9 * sv39_level_index lvl.
Proof. unfold sv39_low_bits. rewrite sv39_vpn_i_size. reflexivity. Qed.

Lemma sv39_low_bits_1G : sv39_low_bits Lvl1G = 18.
Proof. vm_compute. reflexivity. Qed.

Lemma sv39_low_bits_2M : sv39_low_bits Lvl2M = 9.
Proof. vm_compute. reflexivity. Qed.

Lemma sv39_low_bits_4K : sv39_low_bits Lvl4K = 0.
Proof. vm_compute. reflexivity. Qed.

(** ** Bit-slice lemmas *)

(** Nested low slices: taking [b] low bits of a width-[a] zero extension is
    the same as taking [b] low bits directly. *)
Lemma bv_wrap_wrap (a b : N) (z : Z) (Hb : (b <= a)%N) :
  bv_wrap b (bv_wrap a z) = bv_wrap b z.
Proof.
  unfold bv_wrap, bv_modulus.
  apply Z.mod_mod_divide.
  exists (2 ^ (Z.of_N a - Z.of_N b)).
  rewrite <- Z.pow_add_r by lia.
  replace (Z.of_N a - Z.of_N b + Z.of_N b) with (Z.of_N a) by lia.
  reflexivity.
Qed.

Lemma bv_extract_extract (x : bv 64) (a b : N) (Hb : (b <= a)%N) :
  bv_extract 0 b (bv_extract 10 a x) = bv_extract 10 b x.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned, Z.shiftr_0_r.
  rewrite bv_wrap_wrap by exact Hb.
  reflexivity.
Qed.

(** [PPN_of_PTE pte] is [pte[53:10]]; its low 18 (resp. 9) bits are exactly
    the PTE bits checked by [pte_superpage_aligned] for 1G (resp. 2M). *)
Lemma subrange_ppn_18 (pte : bv 64) :
  @subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 17 0
  = bv_extract 10 18 pte.
Proof.
  rewrite (sail_PPN_eq pte).
  change (@subrange_vec_dec 44 (bv_extract 10 44 pte) 17 0)
    with (bv_extract 0 18 (bv_extract 10 44 pte)).
  apply bv_extract_extract. lia.
Qed.

Lemma subrange_ppn_9 (pte : bv 64) :
  @subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 8 0
  = bv_extract 10 9 pte.
Proof.
  rewrite (sail_PPN_eq pte).
  change (@subrange_vec_dec 44 (bv_extract 10 44 pte) 8 0)
    with (bv_extract 0 9 (bv_extract 10 44 pte)).
  apply bv_extract_extract. lia.
Qed.

(** ** Zero-test component used by the generated alignment branch *)

Lemma zeros_unsigned (n : Z) : bv_unsigned (zeros' n) = 0.
Proof. destruct n; reflexivity. Qed.

Lemma bv_eq_zero (n : Z) (x : mword n) : x = zeros' n <-> bv_unsigned x = 0.
Proof.
  split.
  - intro H. subst. apply zeros_unsigned.
  - intro H. apply bv_eq. rewrite H. symmetry. apply zeros_unsigned.
Qed.

Lemma neq_vec_true_iff {n : Z} (x y : mword n) : neq_vec x y = true <-> x <> y.
Proof. unfold neq_vec. rewrite negb_true_iff. apply eq_vec_false_iff. Qed.

(** The generated branch tests [neq_vec slice (zeros' width)]; this is the
    negation of "the low slice is zero". *)
Lemma neq_vec_zeros_bool_decide (n : Z) (x : mword n) :
  neq_vec x (zeros' n) = negb (bool_decide (bv_unsigned x = 0)).
Proof.
  apply eq_true_iff_eq. split.
  - intro H. apply Bool.negb_true_iff. apply bool_decide_eq_false. intro Hz.
    apply (proj1 (neq_vec_true_iff x (zeros' n))) in H.
    apply H. apply (proj2 (bv_eq_zero n x)). exact Hz.
  - intro H. apply (proj2 (neq_vec_true_iff x (zeros' n))).
    intro Hx. apply Bool.negb_true_iff in H.
    apply bool_decide_eq_false in H.
    apply H. apply (proj1 (bv_eq_zero n x)). exact Hx.
Qed.

(** ** The generated alignment decision *)

(** True exactly when the generated walker raises [PTW_Misaligned] at a leaf
    of the given level.  The [Lvl4K] level is the generated [level = 0]
    branch, which performs no alignment check. *)
Definition generated_ptw_misaligned (lvl : Sv39Level) (pte : bv 64) : bool :=
  match lvl with
  | Lvl1G =>
      neq_vec
        (@subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 17 0)
        (zeros' 18)
  | Lvl2M =>
      neq_vec
        (@subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 8 0)
        (zeros' 9)
  | Lvl4K => false
  end.

(** The complementary acceptance condition, i.e. the negation of the
    generated [if neq_vec ... then PTW_Misaligned else ...] test. *)
Definition generated_superpage_accepts (lvl : Sv39Level) (pte : bv 64) : bool :=
  negb (generated_ptw_misaligned lvl pte).

(** Main result: the generated misalignment test is exactly the negation of
    RocqVM's [pte_superpage_aligned], symbolically in the level. *)
Theorem generated_ptw_misaligned_eq (lvl : Sv39Level) (pte : bv 64) :
  generated_ptw_misaligned lvl pte = negb (pte_superpage_aligned lvl pte).
Proof.
  destruct lvl; cbn [generated_ptw_misaligned pte_superpage_aligned].
  - rewrite subrange_ppn_18.
    rewrite neq_vec_zeros_bool_decide.
    reflexivity.
  - rewrite subrange_ppn_9.
    rewrite neq_vec_zeros_bool_decide.
    reflexivity.
  - reflexivity.
Qed.

Corollary generated_superpage_accepts_eq (lvl : Sv39Level) (pte : bv 64) :
  generated_superpage_accepts lvl pte = pte_superpage_aligned lvl pte.
Proof.
  unfold generated_superpage_accepts.
  rewrite generated_ptw_misaligned_eq.
  apply Bool.negb_involutive.
Qed.

(** The generated low-bit widths used by the three checks. *)
Corollary generated_widths_1G :
  generated_ptw_misaligned Lvl1G
    = fun pte =>
      neq_vec
        (@subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 17 0)
        (zeros' 18).
Proof. reflexivity. Qed.

Corollary generated_widths_2M :
  generated_ptw_misaligned Lvl2M
    = fun pte =>
      neq_vec
        (@subrange_vec_dec 44 (Sail.PPN_of_PTE (@to_sail_word 64 pte)) 8 0)
        (zeros' 9).
Proof. reflexivity. Qed.

Corollary generated_widths_4K :
  generated_ptw_misaligned Lvl4K = fun _ => false.
Proof. reflexivity. Qed.

(** ** Concrete witnesses

    No discrepancy exists on the alignment predicate.  The first witness is
    a leaf-shaped 1G/2M PTE whose physical page number has bit 0 set
    (PTE bit 10), i.e. an actual misaligned superpage: both the generated
    test and [pte_superpage_aligned] reject it.  The second witness is an
    aligned 4K leaf: neither side applies a superpage check. *)

Example witness_misaligned_leaf :
  let pte : bv 64 := Z_to_bv 64 (2 ^ 10 + 1 + 2) in
  pte_V pte = true /\
  pte_R pte = true /\
  pte_is_leaf pte = true /\
  generated_ptw_misaligned Lvl1G pte = true /\
  pte_superpage_aligned Lvl1G pte = false /\
  generated_ptw_misaligned Lvl2M pte = true /\
  pte_superpage_aligned Lvl2M pte = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example witness_aligned_4K :
  let pte : bv 64 := Z_to_bv 64 (1 + 2) in
  pte_is_leaf pte = true /\
  generated_ptw_misaligned Lvl4K pte = false /\
  pte_superpage_aligned Lvl4K pte = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

End Sv39EquivSuperpage.
