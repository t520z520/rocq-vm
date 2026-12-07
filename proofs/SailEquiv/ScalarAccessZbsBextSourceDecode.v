(** * Invert successful source decoding of register BEXT *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge ScalarAccessZbsBextDecode.

Open Scope Z_scope.

Local Ltac invert_bext_opcode Hdecode :=
  first
    [ reflexivity
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | ?decoder = Some _ =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              invert_bext_opcode Hdecode
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              invert_bext_opcode Hdecode
          end
      end ].

Lemma scalar_decoded_bext_opcode raw rd rs1 rs2 :
  decode32 raw = Some (I_Bitmanip BmBEXT rd rs1 rs2) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x33.
Proof.
  intro Hdecode. apply bv_eq.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x33).
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
  invert_bext_opcode Hdecode.
Qed.

Theorem scalar_decoded_bext_fields raw rd rs1 rs2 :
  decode32 raw = Some (I_Bitmanip BmBEXT rd rs1 rs2) ->
  scalar_zbs_register_word raw ST.BEXT /\
  bv_extract 7 5 raw = rd /\ bv_extract 15 5 raw = rs1 /\ bv_extract 20 5 raw = rs2.
Proof.
  intro Hdecode.
  pose proof (scalar_decoded_bext_opcode raw rd rs1 rs2 Hdecode) as Hopcode.
  assert (Hopcode_value : bv_unsigned (bv_extract 0 7 raw) = 0x33) by now rewrite Hopcode.
  set (funct7 := bv_unsigned (bv_extract 25 7 raw)).
  set (funct3 := bv_unsigned (bv_extract 12 3 raw)).
  pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hfunct3_bound.
  change (0 <= funct3 < 8) in Hfunct3_bound.
  assert (Hfunct3_cases : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
                        funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  rewrite Hopcode_value in Hdecode. fold funct7 funct3 in Hdecode.
  destruct (bool_decide (funct7 = 0x00)) eqn:E00; [|
    destruct (bool_decide (funct7 = 0x20)) eqn:E20; [|
    destruct (bool_decide (funct7 = 0x01)) eqn:E01; [|
    destruct (bool_decide (funct7 = 0x05)) eqn:E05; [|
    destruct (bool_decide (funct7 = 0x10)) eqn:E10; [|
    destruct (bool_decide (funct7 = 0x14)) eqn:E14; [|
    destruct (bool_decide (funct7 = 0x24)) eqn:E24; [|
    destruct (bool_decide (funct7 = 0x30)) eqn:E30; [|
    destruct (bool_decide (funct7 = 0x34)) eqn:E34]]]]]]]].
  all: try discriminate Hdecode.
  all: try solve [destruct (bool_decide (funct3 = 1)); discriminate Hdecode].
  all: destruct Hfunct3_cases as [Hf3|[Hf3|[Hf3|[Hf3|[Hf3|[Hf3|[Hf3|Hf3]]]]]]];
    rewrite Hf3 in Hdecode; try discriminate Hdecode.
  apply bool_decide_eq_true in E24.
  inversion Hdecode; subst rd rs1 rs2.
  split.
  - unfold scalar_zbs_register_word. split; [exact Hopcode |].
    split; apply bv_eq; [exact E24 | exact Hf3].
  - repeat split; reflexivity.
Qed.

Corollary scalar_source_decoded_bext_sail raw rd rs1 rs2 :
  decode32 raw = Some (I_Bitmanip BmBEXT rd rs1 rs2) ->
  Sail.ext_decode raw = ST.returnM (ST.ZBS_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, ST.BEXT)).
Proof.
  intro Hdecode.
  destruct (scalar_decoded_bext_fields raw rd rs1 rs2 Hdecode) as (Hfields & Hrd & Hrs1 & Hrs2).
  rewrite scalar_zbs_register_sail_decode_bext by exact Hfields.
  unfold scalar_zbs_register_target. now rewrite Hrd, Hrs1, Hrs2.
Qed.
