From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions list.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition.

Open Scope Z_scope.

(* A bounded certificate for the CSRRWI instruction used by the counter
   write proof:

     csrrwi x0, mcountinhibit, uimm

   with [uimm] symbolic.  Instead of peeling the 370 leading arms of the
   generated Sail decoder symbolically, we check the decoder on the 32
   possible 5-bit immediates and lift the finite check by exhaustiveness. *)

Local Instance csr_instruction_eq_dec : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

Definition csrwi_word (u : bv 5) : word32 :=
  encode_csr_imm (Z_to_bv 12 0x320) u rvc_x0 ST.CSRRW.

Definition csrwi_ins (u : bv 5) : ST.instruction :=
  ST.CSRImm (Z_to_bv 12 0x320, u, ST.Regidx rvc_x0, ST.CSRRW).

(* Boolean checker: the monad must return exactly the expected instruction. *)
Definition csrwi_ok (u : bv 5) : bool :=
  match Sail.ext_decode (csrwi_word u) with
  | ST.Interface.Ret ins => bool_decide (ins = csrwi_ins u)
  | _ => false
  end.

Lemma csrwi_ok_sound u :
  csrwi_ok u = true ->
  Sail.ext_decode (csrwi_word u) = ST.returnM (csrwi_ins u).
Proof.
  unfold csrwi_ok.
  destruct (Sail.ext_decode (csrwi_word u)) as [ins|T oc k] eqn:H.
  - intro Hok. apply bool_decide_eq_true in Hok. subst ins. reflexivity.
  - discriminate.
Qed.

(* Four small chunks keep each VM evaluation and proof term small.  The
   explicit lists are definitionally equal to the corresponding [seqZ]. *)
Definition csrwi_P (z : Z) : Prop := csrwi_ok (Z_to_bv 5 z) = true.

Lemma csrwi_chunk_0 : Forall csrwi_P (seqZ 0 8).
Proof.
  change (Forall csrwi_P
    [0%Z; 1%Z; 2%Z; 3%Z; 4%Z; 5%Z; 6%Z; 7%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrwi_chunk_8 : Forall csrwi_P (seqZ 8 8).
Proof.
  change (Forall csrwi_P
    [8%Z; 9%Z; 10%Z; 11%Z; 12%Z; 13%Z; 14%Z; 15%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrwi_chunk_16 : Forall csrwi_P (seqZ 16 8).
Proof.
  change (Forall csrwi_P
    [16%Z; 17%Z; 18%Z; 19%Z; 20%Z; 21%Z; 22%Z; 23%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrwi_chunk_24 : Forall csrwi_P (seqZ 24 8).
Proof.
  change (Forall csrwi_P
    [24%Z; 25%Z; 26%Z; 27%Z; 28%Z; 29%Z; 30%Z; 31%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrwi_ok_all (u : bv 5) : csrwi_ok u = true.
Proof.
  pose proof (bv_unsigned_in_range 5 u) as Hb.
  change (0 <= bv_unsigned u < 32) in Hb.
  rewrite <- (Z_to_bv_bv_unsigned 5 u).
  destruct (Z.lt_ge_cases (bv_unsigned u) 8) as [H8|H8].
  - exact (proj1 (Forall_seqZ csrwi_P 0 8) csrwi_chunk_0
             (bv_unsigned u) ltac:(lia)).
  - destruct (Z.lt_ge_cases (bv_unsigned u) 16) as [H16|H16].
    + exact (proj1 (Forall_seqZ csrwi_P 8 8) csrwi_chunk_8
               (bv_unsigned u) ltac:(lia)).
    + destruct (Z.lt_ge_cases (bv_unsigned u) 24) as [H24|H24].
      * exact (proj1 (Forall_seqZ csrwi_P 16 8) csrwi_chunk_16
                 (bv_unsigned u) ltac:(lia)).
      * exact (proj1 (Forall_seqZ csrwi_P 24 8) csrwi_chunk_24
                 (bv_unsigned u) ltac:(lia)).
Qed.

Theorem sail_decode_csrwi_mcountinhibit (u : bv 5) :
  Sail.ext_decode (csrwi_word u) = ST.returnM (csrwi_ins u).
Proof. apply csrwi_ok_sound, csrwi_ok_all. Qed.

(* Unfolded form for callers that work directly with the encoder and the
   generated instruction constructor. *)
Corollary sail_decode_csrwi_mcountinhibit_imm (u : bv 5) :
  Sail.ext_decode (encode_csr_imm (Z_to_bv 12 0x320) u rvc_x0 ST.CSRRW) =
  ST.returnM (ST.CSRImm
    (Z_to_bv 12 0x320, u, ST.Regidx rvc_x0, ST.CSRRW)).
Proof. apply sail_decode_csrwi_mcountinhibit. Qed.
