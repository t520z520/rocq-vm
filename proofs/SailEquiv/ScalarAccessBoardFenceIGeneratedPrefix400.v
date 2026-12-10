From RocqVM.Base Require Import Types.
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessCsrDecodeRawPrefix ScalarAccessBoardFenceIGeneratedPrefix
  ScalarAccessBoardFenceIGeneratedPrefix384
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

Definition scalar_fencei_decoder_prefix_400 (raw : word32)
    (fields : scalar_fencei_decode_fields raw) :
  {rest : ST.M ST.instruction | Sail.ext_decode raw = rest}.
Proof.
  eexists.
  abstract (scalar_csr_decoder_resume scalar_fencei_decoder_prefix_384 raw fields;
    destruct fields as [opcode funct];
    lazymatch goal with
    | |- ST.Defs.bind (if ?test then ?yes else ?no) ?k = _ =>
        let Htest := fresh "Hvector_guard_false" in
        assert (Htest : test = false)
          by (scalar_fencei_vector_guard_false raw opcode funct);
        refine (eq_trans
          (scalar_fencei_peel_false_chain test yes no k Htest) _)
    end;
    etransitivity; [apply scalar_fencei_step_none_left|];
    reflexivity).
Defined.
