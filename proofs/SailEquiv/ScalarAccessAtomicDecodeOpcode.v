(** * Source atomic decoding determines the major opcode *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessAtomicNoncanonicalFault.

Open Scope Z_scope.

(* Follow only the selector at the head of the remaining decoder. Once it
   returns an instruction, its constructor determines whether it is atomic. *)
Local Ltac invert_atomic_opcode Hdecode Hatomic :=
  first
    [ reflexivity
    | discriminate Hdecode
    | lazymatch type of Hdecode with
      | Some _ = Some _ =>
          injection Hdecode as <-;
          cbn [scalar_atomic_source_access] in Hatomic;
          contradiction
      | ?decoder = Some _ =>
          lazymatch decoder with
          | if ?test then _ else _ =>
              destruct test; cbn beta iota zeta in Hdecode;
              invert_atomic_opcode Hdecode Hatomic
          | match ?selector with _ => _ end =>
              destruct selector; cbn beta iota zeta in Hdecode;
              invert_atomic_opcode Hdecode Hatomic
          end
      end ].

Theorem scalar_decoded_atomic_opcode raw ins aw rs1 access lrsc :
  decode32 raw = Some ins ->
  scalar_atomic_source_access ins aw rs1 access lrsc ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F.
Proof.
  intros Hdecode Hatomic. apply bv_eq.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x2F).
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  remember (bv_unsigned (bv_extract 0 7 raw)) as opcode.
  invert_atomic_opcode Hdecode Hatomic.
Qed.

Corollary scalar_decoded_lr_opcode raw aw aq rl rd rs1 :
  decode32 raw = Some (I_LR aw aq rl rd rs1) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F.
Proof.
  intro Hdecode.
  exact (scalar_decoded_atomic_opcode raw _ aw rs1 AccLoad true Hdecode
    (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.

Corollary scalar_decoded_sc_opcode raw aw aq rl rd rs1 rs2 :
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F.
Proof.
  intro Hdecode.
  exact (scalar_decoded_atomic_opcode raw _ aw rs1 AccStore true Hdecode
    (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.

Corollary scalar_decoded_amo_opcode raw aw op aq rl rd rs1 rs2 :
  decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F.
Proof.
  intro Hdecode.
  exact (scalar_decoded_atomic_opcode raw _ aw rs1 AccAMO false Hdecode
    (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
Qed.
