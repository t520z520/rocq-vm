From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix
  ScalarAccessBoardFenceIGeneratedPrefix408
  ScalarAccessBoardFenceIVectorOpcodeReject.

Open Scope Z_scope.

Local Lemma scalar_fencei_peel_false_chain {A B} (test : bool)
    (yes no : ST.M (option A)) (k : option A -> ST.M B) :
  test = false ->
  ST.Defs.bind (if test then yes else no) k = ST.Defs.bind no k.
Proof. intros ->. reflexivity. Qed.

Local Lemma scalar_fencei_step_none_left {A B}
    (k1 : A -> ST.M B) (k2 : ST.M B) :
  ST.Defs.bind (ST.returnM (@None A))
    (fun value => match value with Some result => k1 result | None => k2 end) = k2.
Proof. reflexivity. Qed.

Local Ltac scalar_fencei_vector_guard_false raw opcode funct :=
  repeat (apply andb_false_iff; right);
  change (@eq_vec 7 (@subrange_vec_dec 32 raw 6 0)
    (Z_to_bv 7 119) = false);
  exact (scalar_fencei_vector_opcode_reject raw (conj opcode funct)).

Local Ltac scalar_fencei_skip_svinval_guard raw opcode funct :=
  lazymatch goal with
  | |- ST.Defs.bind
      (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Svinval)
        (ST.returnM ?test)) ?branch = _ =>
      refine (eq_trans
        (ScalarAccessBoardFenceIGeneratedPrefix.scalar_fencei_skip_svinval
          test branch ltac:(scalar_fencei_reject_guard raw opcode funct)) _);
      cbn beta iota zeta
  end.

Definition scalar_fencei_decoder_prefix_416 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_408 raw fields;
    destruct fields as [opcode funct];
    scalar_fencei_skip_svinval_guard raw opcode funct;
    reflexivity).
Defined.
