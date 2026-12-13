(** * Canonical field reconstruction for raw conditional branches *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield ExecEquiv_Branch DecodeEquiv_Branch
  ScalarAccessAtomicEncodingCoverage.

Open Scope Z_scope.

Local Ltac join_branch_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H;
  clear H.

Definition scalar_raw_branch_immediate (raw : word32) : bv 12 :=
  bv_concat 12 (bv_extract 31 1 raw)
    (bv_concat 11 (bv_extract 7 1 raw)
      (bv_concat 10 (bv_extract 25 6 raw) (bv_extract 8 4 raw))).

Lemma scalar_branch_raw_encode raw op :
  bv_extract 0 7 raw = Z_to_bv 7 0x63 ->
  bv_extract 12 3 raw = bop_funct3 op ->
  encode_branch op (scalar_raw_branch_immediate raw)
    (bv_extract 15 5 raw) (bv_extract 20 5 raw) = raw.
Proof.
  intros Hop Hfunct. unfold encode_branch, scalar_raw_branch_immediate.
  rewrite <- Hop, <- Hfunct.
  rewrite (extract_concat_high 1%N 11%N 1%N) by lia.
  rewrite (extract_concat_low 1%N 11%N 4%N 6%N) by lia.
  rewrite (extract_concat_low 1%N 10%N 4%N 6%N) by lia.
  rewrite (extract_concat_high 6%N 4%N 6%N) by lia.
  rewrite (extract_concat_low 1%N 11%N 0%N 4%N) by lia.
  rewrite (extract_concat_low 1%N 10%N 0%N 4%N) by lia.
  rewrite (extract_concat_low 6%N 4%N 0%N 4%N) by lia.
  rewrite (extract_concat_low 1%N 11%N 10%N 1%N) by lia.
  rewrite (extract_concat_high 1%N 10%N 1%N) by lia.
  rewrite !extract_all.
  join_branch_slice 1%N 7%N raw.
  join_branch_slice 4%N 8%N raw.
  join_branch_slice 3%N 12%N raw.
  join_branch_slice 5%N 15%N raw.
  join_branch_slice 5%N 20%N raw.
  join_branch_slice 6%N 25%N raw.
  join_branch_slice 1%N 31%N raw.
  apply extract_all.
Qed.

Theorem scalar_branch_raw_decode raw op rs1 rs2 imm :
  bv_extract 0 7 raw = Z_to_bv 7 0x63 ->
  decode32 raw = Some (I_Branch op rs1 rs2 imm) ->
  exists sop imm12,
    raw = encode_branch sop imm12 rs1 rs2 /\
    op = vm_bop sop /\ imm = sext64 (bv_concat 13 imm12 (Z_to_bv 1 0)).
Proof.
  intros Hopcode Hdecode.
  pose proof Hdecode as Horiginal.
  assert (Hop : bv_unsigned (bv_extract 0 7 raw) = 0x63).
  { rewrite Hopcode. reflexivity. }
  assert (Hrange : 0 <= bv_unsigned (bv_extract 12 3 raw) < 8).
  { apply bv_unsigned_in_range. }
  set (f := bv_unsigned (bv_extract 12 3 raw)) in *.
  assert (Hcases : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7) by lia.
  destruct Hcases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]; unfold f in Hf;
    unfold decode32 in Hdecode; cbn beta zeta in Hdecode;
    rewrite Hop, Hf in Hdecode; try discriminate Hdecode.
  all: inversion Hdecode; subst op rs1 rs2 imm.
  all: lazymatch goal with
    | H : bv_unsigned (bv_extract 12 3 ?word) = ?n |- _ =>
      let sop := lazymatch n with
        | 0 => constr:(ST.BEQ) | 1 => constr:(ST.BNE) | 4 => constr:(ST.BLT)
        | 5 => constr:(ST.BGE) | 6 => constr:(ST.BLTU) | 7 => constr:(ST.BGEU)
        end in
      assert (Hencoding : encode_branch sop (scalar_raw_branch_immediate word)
        (bv_extract 15 5 word) (bv_extract 20 5 word) = word) by
        (apply scalar_branch_raw_encode; [exact Hopcode | apply bv_eq; rewrite H; reflexivity]);
      exists sop, (scalar_raw_branch_immediate word); split; [symmetry; exact Hencoding|];
      split; [reflexivity|];
      pose proof (vm_decode_branch sop (scalar_raw_branch_immediate word)
        (bv_extract 15 5 word) (bv_extract 20 5 word)) as Hencoded_decode;
      rewrite Hencoding, Horiginal in Hencoded_decode;
      exact (f_equal (fun decoded =>
        match decoded with Some (I_Branch _ _ _ delta) => delta | _ => Z_to_bv 64 0 end)
        Hencoded_decode)
    end.
Qed.
