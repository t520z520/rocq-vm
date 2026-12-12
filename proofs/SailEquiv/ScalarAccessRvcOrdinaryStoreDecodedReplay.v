(** * Focused compressed-store source decode, inversion, and replay *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun JumpAlignment
  ScalarAccessRvcMemoryDecode
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcWordMemoryDecodeFocused.

Open Scope Z_scope.

Record RvcStoreEncoding := mkRvcStoreEncoding {
  rvc_store_width : AccessWidth;
  rvc_store_base : reg_id;
  rvc_store_data_register : reg_id;
  rvc_store_offset : mword 12;
  rvc_store_instruction : ST.instruction;
}.

Definition rvc_ordinary_store_encoding (half : word16) : RvcStoreEncoding :=
  match bv_bit half 1, bv_bit half 13 with
  | true, true =>
      mkRvcStoreEncoding W8 rvc_x2 (rvc_stack_doubleword_memory_operand true half)
        (bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half))
        (sail_rvc_stack_doubleword_memory_instruction true half)
  | true, false =>
      mkRvcStoreEncoding W4 rvc_x2 (rvc_stack_word_memory_operand true half)
        (bv_zero_extend 12 (rvc_stack_word_memory_offset true half))
        (sail_rvc_stack_word_memory_instruction true half)
  | false, true =>
      mkRvcStoreEncoding W8 (rvc_doubleword_base half) (rvc_doubleword_operand half)
        (bv_zero_extend 12 (rvc_doubleword_offset half))
        (sail_rvc_doubleword_instruction true half)
  | false, false =>
      mkRvcStoreEncoding W4 (rvc_reg (bv_extract 7 3 half)) (rvc_reg (bv_extract 2 3 half))
        (bv_zero_extend 12 (rvc_word_memory_offset half))
        (sail_rvc_word_memory_instruction true half)
  end.

Definition rvc_ordinary_store_bits (half : word16) : Prop :=
  bv_extract 0 2 half = Z_to_bv 2 (if bv_bit half 1 then 2 else 0) /\
  bv_extract 13 3 half = Z_to_bv 3 (if bv_bit half 13 then 7 else 6).

Theorem rvc_ordinary_store_decode_execute_agrees fallback s half :
  rvc_ordinary_store_bits half ->
  sail_misa_c_enabled s ->
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let instruction := rvc_store_instruction encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  decode16 half = Some (I_Store w rs1 rs2 (sext64 imm)) /\
  (exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed half)
    s instruction s tr) /\
  Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected).
Proof.
  intros (Hq & Hf) Hc.
  unfold rvc_ordinary_store_encoding.
  destruct (bv_bit half 1), (bv_bit half 13); cbn beta iota zeta in *.
  - destruct (rvc_stack_doubleword_memory_decode_execute_agrees fallback s half true
      Hc Hq Hf ltac:(intro Hfalse; discriminate Hfalse)) as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_stack_word_memory_decode_execute_agrees fallback s half true
      Hc Hq Hf ltac:(intro Hfalse; discriminate Hfalse)) as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_doubleword_decode_execute_agrees fallback s half true Hc Hq Hf)
      as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_word_memory_decode_execute_agrees fallback s half true Hc Hq Hf)
      as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
Qed.

Local Lemma bv_bit_extract_gen_focused (n i w : N) (x : bv n) (k : N) (Hk : (k < w)%N) :
  bv_bit (bv_extract i w x) k = bv_bit x (i + k)%N.
Proof.
  unfold bv_bit.
  rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (Hlt : (Z.of_N k <? Z.of_N w)%Z = true).
  { apply Z.ltb_lt. apply (proj1 (N2Z.inj_lt k w)). exact Hk. }
  rewrite Hlt, andb_true_l.
  rewrite Z.shiftr_spec by lia.
  rewrite N2Z.inj_add, Z.add_comm.
  reflexivity.
Qed.


Local Lemma rvc_source_store_quadrant_funct3 half w rs1 rs2 imm :
  decode16 half = Some (I_Store w rs1 rs2 imm) ->
  (bv_unsigned (bv_extract 0 2 half) = 0 \/ bv_unsigned (bv_extract 0 2 half) = 2) /\
  (bv_unsigned (bv_extract 13 3 half) = 6 \/ bv_unsigned (bv_extract 13 3 half) = 7).
Proof.
  intro Hdecoded.
  pose proof (bv_unsigned_in_range 2 (bv_extract 0 2 half)) as Hq_range.
  pose proof (bv_unsigned_in_range 3 (bv_extract 13 3 half)) as Hf_range.
  change (0 <= bv_unsigned (bv_extract 0 2 half) < 4) in Hq_range.
  change (0 <= bv_unsigned (bv_extract 13 3 half) < 8) in Hf_range.
  set (q := bv_unsigned (bv_extract 0 2 half)).
  set (f := bv_unsigned (bv_extract 13 3 half)).
  assert (Hq : q = 0 \/ q = 1 \/ q = 2 \/ q = 3) by (fold q in Hq_range; lia).
  assert (Hf : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7)
    by (fold f in Hf_range; lia).
  unfold decode16 in Hdecoded. cbn beta zeta in Hdecoded. fold q f in Hdecoded.
  destruct Hq as [Hq | [Hq | [Hq | Hq]]]; rewrite Hq in Hdecoded; try discriminate Hdecoded.
  all: destruct Hf as [Hf | [Hf | [Hf | [Hf | [Hf | [Hf | [Hf | Hf]]]]]]];
    rewrite Hf in Hdecoded; cbn beta iota zeta in Hdecoded.
  all: try solve [
    repeat match type of Hdecoded with
    | context [if ?b then _ else _] => destruct b in Hdecoded
    end; discriminate Hdecoded].
  all: try solve [split; first [now left | now right]].
  pose proof (bv_unsigned_in_range 2 (bv_extract 10 2 half)) as Hd_range.
  change (0 <= bv_unsigned (bv_extract 10 2 half) < 4) in Hd_range.
  set (op := bv_unsigned (bv_extract 10 2 half)) in *.
  assert (Hop : op = 0 \/ op = 1 \/ op = 2 \/ op = 3) by lia.
  destruct Hop as [Hop | [Hop | [Hop | Hop]]]; rewrite Hop in Hdecoded;
    try discriminate Hdecoded.
  pose proof (bv_unsigned_in_range 2 (bv_extract 5 2 half)) as Hminor_range.
  change (0 <= bv_unsigned (bv_extract 5 2 half) < 4) in Hminor_range.
  set (minor := bv_unsigned (bv_extract 5 2 half)) in *.
  assert (Hminor : minor = 0 \/ minor = 1 \/ minor = 2 \/ minor = 3) by lia.
  destruct (bv_bit half 12), Hminor as [Hm | [Hm | [Hm | Hm]]];
    rewrite Hm in Hdecoded; discriminate Hdecoded.
Qed.

Theorem rvc_ordinary_store_bits_from_source_decode half w rs1 rs2 imm :
  decode16 half = Some (I_Store w rs1 rs2 imm) ->
  rvc_ordinary_store_bits half.
Proof.
  intro Hdecode.
  destruct (rvc_source_store_quadrant_funct3 half w rs1 rs2 imm Hdecode)
    as ([Hq | Hq] & [Hf | Hf]).
  all: match type of Hq with
    | _ = ?q =>
        assert (Hoq : bv_extract 0 2 half = Z_to_bv 2 q)
          by (apply bv_eq; rewrite Hq; reflexivity)
    end.
  all: match type of Hf with
    | _ = ?f =>
        assert (Hof : bv_extract 13 3 half = Z_to_bv 3 f)
          by (apply bv_eq; rewrite Hf; reflexivity)
    end.
  all: pose proof (bv_bit_extract_gen_focused 16 0 2 half 1 ltac:(lia)) as Hstack;
    change (bv_bit (bv_extract 0 2 half) 1 = bv_bit half 1) in Hstack;
    pose proof (bv_bit_extract_gen_focused 16 13 3 half 0 ltac:(lia)) as Hwide;
    change (bv_bit (bv_extract 13 3 half) 0 = bv_bit half 13) in Hwide;
    unfold rvc_ordinary_store_bits; rewrite <- Hstack, <- Hwide.
  all: rewrite Hoq, Hof; split; reflexivity.
Qed.

Theorem rvc_ordinary_store_replay_from_source_decode
    fallback s half w rs1 rs2 delta :
  decode16 half = Some (I_Store w rs1 rs2 delta) ->
  sail_misa_c_enabled s ->
  exists imm instruction tr,
    delta = sext64 imm /\
    sail_run (with_registers fallback) (Sail.ext_decode_compressed half)
      s instruction s tr /\
    Sail.execute instruction = ST.returnM (ST.ExecuteAs
      (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))).
Proof.
  intros Hdecode Hc.
  pose proof (rvc_ordinary_store_bits_from_source_decode half w rs1 rs2 delta Hdecode)
    as Hbits.
  destruct (rvc_ordinary_store_decode_execute_agrees fallback s half Hbits Hc)
    as (Hsource & (tr & Hgen) & Hexec).
  set (enc := rvc_ordinary_store_encoding half) in *.
  rewrite Hdecode in Hsource.
  injection Hsource as Hw Hrs1 Hrs2 Hdelta.
  subst w rs1 rs2 delta.
  exists (rvc_store_offset enc), (rvc_store_instruction enc), tr.
  exact (conj eq_refl (conj Hgen Hexec)).
Qed.
