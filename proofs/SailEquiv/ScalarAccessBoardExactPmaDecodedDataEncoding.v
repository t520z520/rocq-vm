(** * Package decoded scalar data accesses for exact aligned board replay *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAlignedDataReplay.
From RocqVMProofs.SailEquiv Require Export ScalarAccessDecodedDataOpcode.

Open Scope Z_scope.

(** Once the caller has established the applicable physical route, a decoded
    source load/store packages directly into the exact aligned-data encoding
    consumed by the replay round. *)
Theorem scalar_decoded_load_aligned_data_encoding h s tlb ic raw w signed rd rs delta :
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_exact_board_aligned_data_route h s tlb ic AccLoad
    (bv_add (read_xreg h rs) delta) w ->
  scalar_exact_board_aligned_data_encoding h s tlb ic raw.
Proof.
  intros Hdecode Hroute.
  eapply ExactAlignedLoad; [|exact Hdecode|exact Hroute].
  exact (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode).
Qed.

Theorem scalar_decoded_store_aligned_data_encoding h s tlb ic raw w rs1 rs2 delta :
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  scalar_exact_board_aligned_data_route h s tlb ic AccStore
    (bv_add (read_xreg h rs1) delta) w ->
  scalar_exact_board_aligned_data_encoding h s tlb ic raw.
Proof.
  intros Hdecode Hroute.
  eapply ExactAlignedStore; [|exact Hdecode|exact Hroute].
  exact (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode).
Qed.
