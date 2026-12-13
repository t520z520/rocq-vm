(** * Common decoding interface for C.LW, C.LD, C.LWSP and C.LDSP *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun JumpAlignment
  ScalarAccessRvcMemoryDecode ScalarAccessRvcWordMemoryDecode
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode.

Open Scope Z_scope.

Record RvcLoadEncoding := mkRvcLoadEncoding {
  rvc_load_width : AccessWidth;
  rvc_load_base : reg_id;
  rvc_load_destination : reg_id;
  rvc_load_offset : mword 12;
  rvc_load_instruction : ST.instruction;
}.

Definition rvc_ordinary_load_encoding (half : word16) : RvcLoadEncoding :=
  match bv_bit half 1, bv_bit half 13 with
  | true, true =>
      mkRvcLoadEncoding W8 rvc_x2 (bv_extract 7 5 half)
        (bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half))
        (sail_rvc_stack_doubleword_memory_instruction false half)
  | true, false =>
      mkRvcLoadEncoding W4 rvc_x2 (bv_extract 7 5 half)
        (bv_zero_extend 12 (rvc_stack_word_memory_offset false half))
        (sail_rvc_stack_word_memory_instruction false half)
  | false, true =>
      mkRvcLoadEncoding W8 (rvc_doubleword_base half) (rvc_doubleword_operand half)
        (bv_zero_extend 12 (rvc_doubleword_offset half))
        (sail_rvc_doubleword_instruction false half)
  | false, false =>
      mkRvcLoadEncoding W4 (rvc_reg (bv_extract 7 3 half)) (rvc_reg (bv_extract 2 3 half))
        (bv_zero_extend 12 (rvc_word_memory_offset half))
        (sail_rvc_word_memory_instruction false half)
  end.

Definition rvc_ordinary_load_bits (half : word16) : Prop :=
  bv_extract 0 2 half = Z_to_bv 2 (if bv_bit half 1 then 2 else 0) /\
  bv_extract 13 3 half = Z_to_bv 3 (if bv_bit half 13 then 3 else 2) /\
  (bv_bit half 1 = true -> bv_unsigned (bv_extract 7 5 half) <> 0).

Theorem rvc_ordinary_load_decode_execute_agrees fallback s half :
  rvc_ordinary_load_bits half ->
  sail_misa_c_enabled s ->
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let instruction := rvc_load_instruction encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  decode16 half = Some (I_Load w true rd rs (sext64 imm)) /\
  (exists tr, sail_run (with_registers fallback) (Sail.ext_decode_compressed half)
    s instruction s tr) /\
  Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected).
Proof.
  intros (Hq & Hf & Hrd) Hc.
  unfold rvc_ordinary_load_encoding.
  destruct (bv_bit half 1) eqn:Hstack, (bv_bit half 13) eqn:Hwide;
    cbn beta iota zeta in *.
  - destruct (rvc_stack_doubleword_memory_decode_execute_agrees fallback s half false
      Hc Hq Hf (fun _ => Hrd eq_refl)) as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_stack_word_memory_decode_execute_agrees fallback s half false
      Hc Hq Hf (fun _ => Hrd eq_refl)) as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_doubleword_decode_execute_agrees fallback s half false Hc Hq Hf)
      as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
  - destruct (rvc_word_memory_decode_execute_agrees fallback s half false Hc Hq Hf)
      as (Hsource & tr & Hdecode & Hredirect).
    exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
Qed.
