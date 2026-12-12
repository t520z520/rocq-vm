(** * Recovering the raw word from a source-decoded FENCE.I *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIEncoding.

Open Scope Z_scope.

Local Lemma split_word_at n m (w : bv (n + m)) :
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

Local Lemma bv_extract_extract_local a b c d n (v : bv n) :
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

Local Lemma split_word_prefix n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) = bv_extract 0 (n + m) w.
Proof.
  pose proof (split_word_at n m (bv_extract 0 (n + m) w)) as H.
  rewrite !bv_extract_extract_local in H by lia.
  exact H.
Qed.

Local Ltac solve_fencei_fields Hdecode :=
  first
    [ solve [split; reflexivity]
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | ?decoder = Some I_FenceI =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              solve_fencei_fields Hdecode
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              solve_fencei_fields Hdecode
          end
      end ].

Local Lemma scalar_fencei_decoded_opcode raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 7 raw = Z_to_bv 7 0x0f /\
  bv_extract 12 3 raw = Z_to_bv 3 1.
Proof.
  intro Hdecode.
  assert (fields : bv_unsigned (bv_extract 0 7 raw) = 0x0f /\
    bv_unsigned (bv_extract 12 3 raw) = 1).
  { unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
    remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
    remember (bv_unsigned (bv_extract 12 3 raw)) as funct3.
    solve_fencei_fields Hdecode. }
  destruct fields as [Hopcode Hfunct3].
  split; apply bv_eq; assumption.
Qed.

Theorem scalar_fencei_source_decode_iff_fields_focused raw :
  decode32 raw = Some I_FenceI <->
  raw = scalar_fencei_fields_word
    (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw).
Proof.
  split.
  - intro Hdecode.
    destruct (scalar_fencei_decoded_opcode raw Hdecode) as [Hopcode Hfunct3].
    rewrite ScalarAccessBoardFenceIEncoding.scalar_fencei_fields_word_packed.
    unfold ScalarAccessBoardFenceIEncoding.packed_fencei.
    rewrite <- Hopcode, <- Hfunct3.
    pose proof (split_word_prefix 5%N 7%N 32%N raw) as H12.
    change (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw) = bv_extract 0 12 raw) in H12.
    pose proof (split_word_prefix 3%N 12%N 32%N raw) as H15.
    change (bv_concat 15 (bv_extract 12 3 raw) (bv_extract 0 12 raw) = bv_extract 0 15 raw) in H15.
    pose proof (split_word_prefix 5%N 15%N 32%N raw) as H20.
    change (bv_concat 20 (bv_extract 15 5 raw) (bv_extract 0 15 raw) = bv_extract 0 20 raw) in H20.
    pose proof (split_word_prefix 12%N 20%N 32%N raw) as H32.
    change (bv_concat 32 (bv_extract 20 12 raw) (bv_extract 0 20 raw) = bv_extract 0 32 raw) in H32.
    rewrite H12, H15, H20, H32. symmetry. apply extract_all.
  - intro Hpacked. rewrite Hpacked at 1.
    apply scalar_fencei_fields_source_decode.
Qed.

Theorem scalar_fencei_raw_low_bits_focused_no_mem raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3.
Proof.
  intro Hdecode.
  destruct (scalar_fencei_decoded_opcode raw Hdecode) as [Hop _].
  pose proof (bv_extract_extract_local 0%N 2%N 0%N 7%N 32%N raw ltac:(lia)) as Hlow.
  change (bv_extract 0 2 (bv_extract 0 7 raw) = bv_extract 0 2 raw) in Hlow.
  rewrite <- Hlow, Hop.
  apply bv_eq. vm_compute. reflexivity.
Qed.
