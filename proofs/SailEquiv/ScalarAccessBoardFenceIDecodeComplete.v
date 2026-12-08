(** * Recovering the raw word from a source-decoded FENCE.I *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import Bitfield ScalarAccessAtomicEncodingCoverage
  ScalarAccessBoardFenceIFieldsDecode ScalarAccessBoardFenceIEncoding.

Open Scope Z_scope.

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

Theorem scalar_fencei_source_decode_iff_fields raw :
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
    pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 7%N 32%N raw) as H12.
    change (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw) = bv_extract 0 12 raw) in H12.
    pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 3%N 12%N 32%N raw) as H15.
    change (bv_concat 15 (bv_extract 12 3 raw) (bv_extract 0 12 raw) = bv_extract 0 15 raw) in H15.
    pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 15%N 32%N raw) as H20.
    change (bv_concat 20 (bv_extract 15 5 raw) (bv_extract 0 15 raw) = bv_extract 0 20 raw) in H20.
    pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 12%N 20%N 32%N raw) as H32.
    change (bv_concat 32 (bv_extract 20 12 raw) (bv_extract 0 20 raw) = bv_extract 0 32 raw) in H32.
    rewrite H12, H15, H20, H32. symmetry. apply extract_all.
  - intro Hpacked. rewrite Hpacked at 1.
    apply scalar_fencei_fields_source_decode.
Qed.
