(** Light source-decoder inversion for the two 32-bit software traps. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield.

Open Scope Z_scope.

Local Lemma scalar_trap_extract_extract a b c d n (v : bv n) :
  (a + b <= d)%N ->
  bv_extract a b (bv_extract c d v) = bv_extract (c + a) b v.
Proof.
  intro Hab. apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.bits_inj. intro k.
  destruct (Z_lt_ge_dec k 0) as [Hk|Hk]; [now rewrite !Z.testbit_neg_r|].
  destruct (Z_lt_ge_dec k (Z.of_N b)) as [Hkb|Hkb];
    [|rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
  rewrite !Z.mod_pow2_bits_low by lia.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  f_equal. lia.
Qed.

Local Lemma scalar_trap_split_at n m (w : bv (n + m)) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = w.
Proof.
  apply bv_eq. rewrite concat_unsigned_add, bv_extract_unsigned, bv_extract_0_unsigned.
  rewrite Z.shiftr_div_pow2 by lia.
  unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range (n + m) w) as [Hlo Hhi].
  change (bv_unsigned w < 2 ^ Z.of_N (n + m)) in Hhi.
  rewrite N2Z.inj_add, Z.pow_add_r in Hhi by lia.
  assert (Hm : 0 < 2 ^ Z.of_N m) by (apply Z.pow_pos_nonneg; lia).
  assert (Hupper : bv_unsigned w / 2 ^ Z.of_N m < 2 ^ Z.of_N n).
  { apply Z.div_lt_upper_bound; [exact Hm |]. now rewrite Z.mul_comm. }
  rewrite Z.mod_small.
  - pose proof (Z.div_mod (bv_unsigned w) (2 ^ Z.of_N m) ltac:(lia)) as Heq.
    nia.
  - split; [now apply Z.div_pos | exact Hupper].
Qed.

Local Lemma scalar_trap_split_prefix n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 (n + m) w.
Proof.
  pose proof (scalar_trap_split_at n m (bv_extract 0 (n + m) w)) as H.
  rewrite !scalar_trap_extract_extract in H by lia.
  exact H.
Qed.

Local Ltac solve_trap_fields Hdecode :=
  first
    [ solve [repeat split; reflexivity]
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | ?decoder = Some _ =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              solve_trap_fields Hdecode
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              solve_trap_fields Hdecode
          end
      end ].

Local Lemma scalar_ecall_decode_fields raw :
  decode32 raw = Some I_ECall ->
  bv_unsigned (bv_extract 0 7 raw) = 0x73 /\
  bv_unsigned (bv_extract 12 3 raw) = 0 /\
  bv_unsigned (bv_extract 7 5 raw) = 0 /\
  bv_unsigned (bv_extract 15 5 raw) = 0 /\
  bv_unsigned (bv_extract 20 12 raw) = 0.
Proof.
  intro Hdecode.
  assert (Hmajor : bv_unsigned (bv_extract 0 7 raw) = 0x73 /\
      bv_unsigned (bv_extract 12 3 raw) = 0).
  { unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
    remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
    remember (bv_unsigned (bv_extract 12 3 raw)) as funct3.
    solve_trap_fields Hdecode. }
  destruct Hmajor as [Hop Hfunct3].
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hop, Hfunct3 in Hdecode. cbn beta iota zeta in Hdecode.
  destruct (bool_decide
      (bv_unsigned (bv_extract 7 5 raw) = 0 /\
       bv_unsigned (bv_extract 15 5 raw) = 0)) eqn:Hregs;
    cbn beta iota zeta in Hdecode;
    [|destruct (bool_decide
         (bv_unsigned (bv_extract 7 5 raw) = 0 /\
          bv_unsigned (bv_extract 25 7 raw) = 9));
       cbn beta iota zeta in Hdecode; discriminate].
  apply bool_decide_eq_true_1 in Hregs as [Hrd Hrs1].
  assert (Hcsr : bv_unsigned (bv_extract 20 12 raw) = 0).
  { remember (bv_unsigned (bv_extract 20 12 raw)) as csr.
    solve_trap_fields Hdecode. }
  repeat split; assumption.
Qed.

Local Lemma scalar_ebreak_decode_fields raw :
  decode32 raw = Some I_EBreak ->
  bv_unsigned (bv_extract 0 7 raw) = 0x73 /\
  bv_unsigned (bv_extract 12 3 raw) = 0 /\
  bv_unsigned (bv_extract 7 5 raw) = 0 /\
  bv_unsigned (bv_extract 15 5 raw) = 0 /\
  bv_unsigned (bv_extract 20 12 raw) = 1.
Proof.
  intro Hdecode.
  assert (Hmajor : bv_unsigned (bv_extract 0 7 raw) = 0x73 /\
      bv_unsigned (bv_extract 12 3 raw) = 0).
  { unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
    remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
    remember (bv_unsigned (bv_extract 12 3 raw)) as funct3.
    solve_trap_fields Hdecode. }
  destruct Hmajor as [Hop Hfunct3].
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hop, Hfunct3 in Hdecode. cbn beta iota zeta in Hdecode.
  destruct (bool_decide
      (bv_unsigned (bv_extract 7 5 raw) = 0 /\
       bv_unsigned (bv_extract 15 5 raw) = 0)) eqn:Hregs;
    cbn beta iota zeta in Hdecode;
    [|destruct (bool_decide
         (bv_unsigned (bv_extract 7 5 raw) = 0 /\
          bv_unsigned (bv_extract 25 7 raw) = 9));
       cbn beta iota zeta in Hdecode; discriminate].
  apply bool_decide_eq_true_1 in Hregs as [Hrd Hrs1].
  assert (Hcsr : bv_unsigned (bv_extract 20 12 raw) = 1).
  { remember (bv_unsigned (bv_extract 20 12 raw)) as csr.
    solve_trap_fields Hdecode. }
  repeat split; assumption.
Qed.

Local Lemma scalar_trap_join_fields raw upper :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  bv_extract 12 3 raw = Z_to_bv 3 0 ->
  bv_extract 7 5 raw = Z_to_bv 5 0 ->
  bv_extract 15 5 raw = Z_to_bv 5 0 ->
  bv_extract 20 12 raw = Z_to_bv 12 upper ->
  (upper = 0 \/ upper = 1) ->
  raw = Z_to_bv 32 (upper * 2^20 + 0x73).
Proof.
  intros Hop Hfunct3 Hrd Hrs1 Hupper Hupperval.
  pose proof (scalar_trap_split_prefix 5%N 7%N 32%N raw) as H12.
  pose proof (scalar_trap_split_prefix 3%N 12%N 32%N raw) as H15.
  pose proof (scalar_trap_split_prefix 5%N 15%N 32%N raw) as H20.
  pose proof (scalar_trap_split_prefix 12%N 20%N 32%N raw) as H32.
  change (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw) =
    bv_extract 0 12 raw) in H12.
  change (bv_concat 15 (bv_extract 12 3 raw) (bv_extract 0 12 raw) =
    bv_extract 0 15 raw) in H15.
  change (bv_concat 20 (bv_extract 15 5 raw) (bv_extract 0 15 raw) =
    bv_extract 0 20 raw) in H20.
  change (bv_concat 32 (bv_extract 20 12 raw) (bv_extract 0 20 raw) =
    bv_extract 0 32 raw) in H32.
  rewrite <- H12 in H15. rewrite <- H15 in H20. rewrite <- H20 in H32.
  rewrite Hop, Hfunct3, Hrd, Hrs1, Hupper in H32.
  rewrite extract_all in H32.
  destruct Hupperval as [-> | ->]; simpl in H32 |- *.
  - transitivity (bv_concat 32 (Z_to_bv 12 0)
      (bv_concat 20 (Z_to_bv 5 0)
        (bv_concat 15 (Z_to_bv 5 0)
          (bv_concat 12 (Z_to_bv 5 0) (Z_to_bv 7 0x73))))).
    + symmetry. exact H32.
    + apply bv_eq. vm_compute; reflexivity.
  - transitivity (bv_concat 32 (Z_to_bv 12 1)
      (bv_concat 20 (Z_to_bv 5 0)
        (bv_concat 15 (Z_to_bv 5 0)
          (bv_concat 12 (Z_to_bv 5 0) (Z_to_bv 7 0x73))))).
    + symmetry. exact H32.
    + apply bv_eq. vm_compute; reflexivity.
Qed.

Theorem scalar_decode32_ecall_raw_encoding raw :
  decode32 raw = Some I_ECall -> raw = Z_to_bv 32 0x73.
Proof.
  intro Hdecode.
  destruct (scalar_ecall_decode_fields raw Hdecode) as (Hop & Hf3 & Hrd & Hrs1 & Hcsr).
  eapply scalar_trap_join_fields with (upper := 0).
  all: try solve [apply bv_eq; assumption].
  - left; reflexivity.
Qed.

Theorem scalar_decode32_ebreak_raw_encoding raw :
  decode32 raw = Some I_EBreak -> raw = Z_to_bv 32 0x100073.
Proof.
  intro Hdecode.
  destruct (scalar_ebreak_decode_fields raw Hdecode) as (Hop & Hf3 & Hrd & Hrs1 & Hcsr).
  eapply scalar_trap_join_fields with (upper := 1).
  all: try solve [apply bv_eq; assumption].
  - right; reflexivity.
Qed.
