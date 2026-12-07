(** * Common decoding interface for C.SW, C.SD, C.SWSP and C.SDSP *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun JumpAlignment
  ScalarAccessRvcMemoryDecode ScalarAccessRvcWordMemoryDecode
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode.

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
