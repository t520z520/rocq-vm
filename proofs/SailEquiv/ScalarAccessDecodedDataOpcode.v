(** * Successful decoded scalar loads and stores determine the major opcode *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.

Open Scope Z_scope.

(** The decoder result itself excludes reserved funct3 selectors: a successful
    [decode32] to a load/store constructor has selected a legal encoding. *)
Inductive scalar_decoded_data_access : Instr -> Prop :=
| ScalarDecodedLoad w signed rd rs delta :
    scalar_decoded_data_access (I_Load w signed rd rs delta)
| ScalarDecodedStore w rs1 rs2 delta :
    scalar_decoded_data_access (I_Store w rs1 rs2 delta).

Local Ltac invert_data_opcode Hdecode Hdata :=
  first
    [ reflexivity
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | Some _ = Some _ =>
          injection Hdecode as <-;
          inversion Hdata
      | ?decoder = Some _ =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              invert_data_opcode Hdecode Hdata
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              invert_data_opcode Hdecode Hdata
          end
      end ].

Theorem scalar_decoded_load_opcode raw w signed rd rs delta :
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03.
Proof.
  intro Hdecode. apply bv_eq.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x03).
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
  assert (Hdata : scalar_decoded_data_access (I_Load w signed rd rs delta))
    by constructor.
  invert_data_opcode Hdecode Hdata.
Qed.

Theorem scalar_decoded_store_opcode raw w rs1 rs2 delta :
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23.
Proof.
  intro Hdecode. apply bv_eq.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x23).
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
  assert (Hdata : scalar_decoded_data_access (I_Store w rs1 rs2 delta))
    by constructor.
  invert_data_opcode Hdecode Hdata.
Qed.
