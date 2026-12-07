(** * Reconstruct an ordinary LOAD or STORE word from its raw fields *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield MemComposition
  ScalarAccessAtomicEncodingCoverage.

Open Scope Z_scope.

Local Ltac join_instruction_prefix upper lower raw :=
  let Hjoin := fresh "Hjoin" in
  let width := eval compute in (upper + lower)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix upper lower 32%N raw) as Hjoin;
  change (bv_concat width (bv_extract lower upper raw) (bv_extract 0 lower raw) =
    bv_extract 0 width raw) in Hjoin;
  rewrite Hjoin; clear Hjoin.

Theorem scalar_raw_load_encoding raw w signed :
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

Theorem scalar_raw_store_encoding raw w :
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  bv_extract 12 3 raw = bv_concat 3 (Z_to_bv 1 0) (mem_width_bits w) ->
  raw = encode_store w (scalar_raw_store_immediate raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw).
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

Theorem scalar_raw_load_candidate raw :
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
  assert (Hcase : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
      funct3 = 4 \/ funct3 = 5 \/ funct3 = 6) by lia.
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

Theorem scalar_raw_store_candidate raw :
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
