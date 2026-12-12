(** Raw ordinary load/store encodings with only the local bitvector slice
    reconstruction needed here; avoids the broad atomic-coverage dependency. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield MemComposition ScalarAccessDecodedDataOpcode.

Open Scope Z_scope.

Local Lemma scalar_extract_extract a b c d n (v : bv n) :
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

Local Lemma scalar_split_word_at n m (w : bv (n + m)) :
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

Local Lemma scalar_split_word_prefix n m k (w : bv k) :
  bv_concat (n + m) (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 (n + m) w.
Proof.
  pose proof (scalar_split_word_at n m (bv_extract 0 (n + m) w)) as H.
  rewrite !scalar_extract_extract in H by lia.
  exact H.
Qed.

Local Ltac join_instruction_prefix upper lower raw :=
  let Hjoin := fresh "Hjoin" in
  let width := eval compute in (upper + lower)%N in
  pose proof (scalar_split_word_prefix upper lower 32%N raw) as Hjoin;
  change (bv_concat width (bv_extract lower upper raw) (bv_extract 0 lower raw) =
    bv_extract 0 width raw) in Hjoin;
  rewrite Hjoin; clear Hjoin.

Local Lemma scalar_raw_load_encoding raw w signed :
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  bv_extract 12 3 raw =
    bv_concat 3 (Z_to_bv 1 (if negb signed then 1 else 0)) (mem_width_bits w) ->
  raw = encode_load w signed (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw).
Proof.
  intros Hop Hfunct3. symmetry. unfold encode_load.
  rewrite <- Hop, <- Hfunct3.
  join_instruction_prefix 5%N 7%N raw.
  join_instruction_prefix 3%N 12%N raw.
  join_instruction_prefix 5%N 15%N raw.
  join_instruction_prefix 12%N 20%N raw.
  apply extract_all.
Qed.

Definition scalar_raw_store_immediate (raw : word32) : bv 12 :=
  bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw).

Local Lemma scalar_raw_store_encoding raw w :
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  bv_extract 12 3 raw = bv_concat 3 (Z_to_bv 1 0) (mem_width_bits w) ->
  raw = encode_store w (scalar_raw_store_immediate raw)
    (bv_extract 15 5 raw) (bv_extract 20 5 raw).
Proof.
  intros Hop Hfunct3. symmetry. unfold encode_store, scalar_raw_store_immediate.
  rewrite <- Hop, <- Hfunct3.
  rewrite (extract_concat_high 7%N 5%N 7%N), extract_all.
  rewrite (extract_concat_low 7%N 5%N 0%N 5%N) by lia.
  rewrite extract_all.
  join_instruction_prefix 5%N 7%N raw.
  join_instruction_prefix 3%N 12%N raw.
  join_instruction_prefix 5%N 15%N raw.
  join_instruction_prefix 5%N 20%N raw.
  join_instruction_prefix 7%N 25%N raw.
  apply extract_all.
Qed.

Local Lemma scalar_raw_load_candidate raw :
  let funct3 := bv_unsigned (bv_extract 12 3 raw) in
  let imm := bv_extract 20 12 raw in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  funct3 <> 7 ->
  exists w signed,
    (w = W8 -> signed = true) /\
    raw = encode_load w signed imm rs rd /\
    decode32 raw = Some (I_Load w signed rd rs (sext64 imm)).
Proof.
  intros funct3 imm rs rd Hop Hsupported.
  assert (Hbound : 0 <= funct3 < 8) by apply bv_unsigned_in_range.
  assert (Hcase : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/ funct3 = 4 \/ funct3 = 5 \/ funct3 = 6) by lia.
  destruct Hcase as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]];
    [exists W1, true|exists W2, true|exists W4, true|exists W8, true|
     exists W1, false|exists W2, false|exists W4, false].
  all: split; [intros Hwidth; try discriminate Hwidth; reflexivity|].
  all: match goal with
    | |- ?encodes /\ _ =>
        assert (Hraw : encodes) by
          (apply scalar_raw_load_encoding; [exact Hop|apply bv_eq; exact Hf])
    end.
  all: split; [exact Hraw|rewrite Hraw; apply vm_decode_load; intros Hwidth;
    try discriminate Hwidth; reflexivity].
Qed.

Local Lemma scalar_raw_store_candidate raw :
  let funct3 := bv_unsigned (bv_extract 12 3 raw) in
  let imm := scalar_raw_store_immediate raw in
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  funct3 < 4 ->
  exists w, raw = encode_store w imm rs1 rs2 /\
    decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)).
Proof.
  intros funct3 imm rs1 rs2 Hop Hsupported.
  assert (Hbound : 0 <= funct3 < 8) by apply bv_unsigned_in_range.
  assert (Hcase : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3) by lia.
  destruct Hcase as [Hf|[Hf|[Hf|Hf]]]; [exists W1|exists W2|exists W4|exists W8].
  all: match goal with
    | |- ?encodes /\ _ =>
        assert (Hraw : encodes) by
          (apply scalar_raw_store_encoding; [exact Hop|apply bv_eq; exact Hf])
    end.
  all: split; [exact Hraw|rewrite Hraw; apply vm_decode_store].
Qed.

Theorem scalar_decode32_load_raw_encoding raw w signed rd rs delta :
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  (w = W8 -> signed = true) /\
  raw = encode_load w signed (bv_extract 20 12 raw) rs rd /\
  delta = sext64 (bv_extract 20 12 raw).
Proof.
  intro Hdecode.
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hop.
  assert (Hsupported : bv_unsigned (bv_extract 12 3 raw) <> 7).
  { intro Hreserved.
    pose proof (f_equal bv_unsigned Hop) as Hmajor.
    change (bv_unsigned (bv_extract 0 7 raw) = 3) in Hmajor.
    unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
    rewrite Hmajor, Hreserved in Hdecode. discriminate. }
  destruct (scalar_raw_load_candidate raw Hop Hsupported)
    as (width & sign & Hsign & Hraw & Hcandidate).
  rewrite Hdecode in Hcandidate. injection Hcandidate as -> -> -> -> ->.
  exact (conj Hsign (conj Hraw eq_refl)).
Qed.

Theorem scalar_decode32_store_raw_encoding raw w rs1 rs2 delta :
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  raw = encode_store w (scalar_raw_store_immediate raw) rs1 rs2 /\
  delta = sext64 (scalar_raw_store_immediate raw).
Proof.
  intro Hdecode.
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hop.
  assert (Hsupported : bv_unsigned (bv_extract 12 3 raw) < 4).
  { pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 12 3 raw) < 8) in Hrange.
    pose proof (f_equal bv_unsigned Hop) as Hmajor.
    change (bv_unsigned (bv_extract 0 7 raw) = 35) in Hmajor.
    assert (Hcases : bv_unsigned (bv_extract 12 3 raw) < 4 \/
       bv_unsigned (bv_extract 12 3 raw) = 4 \/ bv_unsigned (bv_extract 12 3 raw) = 5 \/
       bv_unsigned (bv_extract 12 3 raw) = 6 \/ bv_unsigned (bv_extract 12 3 raw) = 7) by lia.
    destruct Hcases as [Hlt|[Hbad|[Hbad|[Hbad|Hbad]]]]; [exact Hlt|..];
      unfold decode32 in Hdecode; cbn beta zeta in Hdecode;
      rewrite Hmajor, Hbad in Hdecode; discriminate. }
  destruct (scalar_raw_store_candidate raw Hop Hsupported)
    as (width & Hraw & Hcandidate).
  rewrite Hdecode in Hcandidate. injection Hcandidate as -> -> -> ->.
  exact (conj Hraw eq_refl).
Qed.

Local Lemma scalar_sext64_12_injective (x y : bv 12) :
  sext64 x = sext64 y -> x = y.
Proof.
  intro H.
  apply bv_eq_signed.
  pose proof (f_equal bv_signed H) as Hsigned.
  unfold sext64 in Hsigned.
  rewrite (bv_sign_extend_signed 64 x) in Hsigned by lia.
  rewrite (bv_sign_extend_signed 64 y) in Hsigned by lia.
  exact Hsigned.
Qed.

Theorem scalar_decode32_store_exact_immediate raw w rs1 rs2 imm :
  decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
  raw = encode_store w imm rs1 rs2.
Proof.
  intro Hdecode.
  destruct (scalar_decode32_store_raw_encoding raw w rs1 rs2
    (sext64 imm) Hdecode) as (Hraw & Hdelta).
  assert (Himm : scalar_raw_store_immediate raw = imm).
  { apply scalar_sext64_12_injective. symmetry. exact Hdelta. }
  now rewrite Himm in Hraw.
Qed.

Theorem scalar_decode32_load_exact_immediate raw w signed rd rs imm :
  decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
  (w = W8 -> signed = true) /\
  raw = encode_load w signed imm rs rd.
Proof.
  intro Hdecode.
  destruct (scalar_decode32_load_raw_encoding raw w signed rd rs
    (sext64 imm) Hdecode) as (Hld & Hraw & Hdelta).
  assert (Himm : bv_extract 20 12 raw = imm).
  { apply scalar_sext64_12_injective. symmetry. exact Hdelta. }
  split; [exact Hld|]. now rewrite Himm in Hraw.
Qed.
