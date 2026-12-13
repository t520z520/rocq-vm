(** * A source-decoded CSR determines its encoded word *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield
  CsrComposition ScalarAccessAtomicEncodingCoverage.

Open Scope Z_scope.

Local Ltac invert_csr_opcode Hdecode Hcsr :=
  first
    [ reflexivity
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | Some _ = Some _ =>
          injection Hdecode as <-;
          cbn in Hcsr;
          contradiction
      | ?decoder = Some _ =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              invert_csr_opcode Hdecode Hcsr
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              invert_csr_opcode Hdecode Hcsr
          end
      end ].

Local Lemma scalar_csr_decoded_opcode raw ins :
  decode32 raw = Some ins ->
  (match ins with I_CSRReg _ _ _ _ | I_CSRImm _ _ _ _ => True | _ => False end) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x73.
Proof.
  intros Hdecode Hcsr. apply bv_eq.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x73).
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
  invert_csr_opcode Hdecode Hcsr.
Qed.

Local Ltac join_csr_prefix n m raw :=
  let Hjoin := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix n m 32 raw) as Hjoin;
  change (bv_concat width (bv_extract m n raw) (bv_extract 0 m raw) =
    bv_extract 0 width raw) in Hjoin;
  rewrite Hjoin;
  clear Hjoin.

Local Lemma scalar_csr_join_fields raw immediate op :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  bv_extract 12 3 raw = csr_funct3 immediate op ->
  raw = encode_csr_raw
    (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) immediate op.
Proof.
  intros Hopcode Hfunct. symmetry. unfold encode_csr_raw.
  rewrite <- Hopcode, <- Hfunct.
  join_csr_prefix 5%N 7%N raw.
  join_csr_prefix 3%N 12%N raw.
  join_csr_prefix 5%N 15%N raw.
  join_csr_prefix 12%N 20%N raw.
  apply extract_all.
Qed.

Local Definition scalar_csr_source_instruction csr src rd (immediate : bool) op : Instr :=
  if immediate then I_CSRImm (vm_csrop op) rd src csr
  else I_CSRReg (vm_csrop op) rd src csr.

Local Lemma scalar_csr_decoded_word raw csr src rd immediate op :
  decode32 raw = Some (scalar_csr_source_instruction csr src rd immediate op) ->
  raw = encode_csr_raw csr src rd immediate op.
Proof.
  intro Hdecode.
  assert (Hopcode : bv_extract 0 7 raw = Z_to_bv 7 0x73).
  { eapply scalar_csr_decoded_opcode; [exact Hdecode|]. destruct immediate; exact I. }
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hopcode in Hdecode.
  change (bv_unsigned (Z_to_bv 7 0x73)) with 0x73 in Hdecode.
  cbn iota in Hdecode.
  set (funct3 := bv_unsigned (bv_extract 12 3 raw)) in Hdecode.
  assert (Hbound : 0 <= funct3 < 8).
  { exact (bv_unsigned_in_range 3 (bv_extract 12 3 raw)). }
  assert (Hfunct : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
                  funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  destruct immediate, op; cbn [scalar_csr_source_instruction vm_csrop] in Hdecode.
  all: destruct Hfunct as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
    rewrite Hf in Hdecode; cbn beta iota zeta in Hdecode; try discriminate Hdecode.
  all: try solve [
    repeat match type of Hdecode with
    | context [if ?test then _ else _] => destruct test in Hdecode; cbn beta iota zeta in Hdecode
    | context [match ?selector with _ => _ end] =>
        destruct selector in Hdecode; cbn beta iota zeta in Hdecode
    end;
    discriminate Hdecode].
  all: inversion Hdecode; subst csr src rd;
    apply scalar_csr_join_fields; [exact Hopcode|];
    apply bv_eq; exact Hf.
Qed.

Theorem scalar_decoded_csrreg_is_encoded raw csr rs1 rd op :
  decode32 raw = Some (I_CSRReg (vm_csrop op) rd rs1 csr) ->
  raw = encode_csr_reg csr rs1 rd op.
Proof.
  exact (scalar_csr_decoded_word raw csr rs1 rd false op).
Qed.

Theorem scalar_decoded_csrimm_is_encoded raw csr uimm rd op :
  decode32 raw = Some (I_CSRImm (vm_csrop op) rd uimm csr) ->
  raw = encode_csr_imm csr uimm rd op.
Proof.
  exact (scalar_csr_decoded_word raw csr uimm rd true op).
Qed.
