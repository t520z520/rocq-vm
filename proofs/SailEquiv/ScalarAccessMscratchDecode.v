(** Both register operands of the mscratch CSR instructions are arbitrary. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions list.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition.

Open Scope Z_scope.

Local Instance mscratch_instruction_eq : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

Local Definition mscratch_decode_matches (op : ST.csrop) (src dst : Z) : bool :=
  let csr := Z_to_bv 12 0x340 in
  let rs1 := Z_to_bv 5 src in
  let rd := Z_to_bv 5 dst in
  match Sail.ext_decode (encode_csr_reg csr rs1 rd op) with
  | ST.Interface.Ret ins =>
      bool_decide (ins = ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op))
  | _ => false
  end.

Local Lemma mscratch_decode_matches_sound op src dst :
  mscratch_decode_matches op src dst = true ->
  let csr := Z_to_bv 12 0x340 in
  let rs1 := Z_to_bv 5 src in
  let rd := Z_to_bv 5 dst in
  Sail.ext_decode (encode_csr_reg csr rs1 rd op) =
  ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  unfold mscratch_decode_matches. cbn zeta.
  destruct (Sail.ext_decode (encode_csr_reg (Z_to_bv 12 0x340)
    (Z_to_bv 5 src) (Z_to_bv 5 dst) op)) as [ins | T oc k]; [|discriminate].
  intros H. apply bool_decide_eq_true in H. now subst ins.
Qed.

Local Definition mscratch_decode_all (op : ST.csrop) : bool :=
  forallb (fun src => forallb (mscratch_decode_matches op src) (seqZ 0 32)) (seqZ 0 32).

Local Lemma mscratch_decode_all_csrrs : mscratch_decode_all ST.CSRRS = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma mscratch_decode_all_csrrc : mscratch_decode_all ST.CSRRC = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma mscratch_decode_all_csrrw : mscratch_decode_all ST.CSRRW = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque mscratch_decode_matches.

Local Lemma mscratch_reg_id_in_range (r : reg_id) : In (bv_unsigned r) (seqZ 0 32).
Proof.
  rewrite <- list_elem_of_In, elem_of_seqZ.
  pose proof (bv_unsigned_in_range 5 r) as Hr.
  change (0 <= bv_unsigned r < 32) in Hr. lia.
Qed.

Theorem sail_decode_mscratch_csr_reg_any rs1 rd op :
  let csr := Z_to_bv 12 0x340 in
  Sail.ext_decode (encode_csr_reg csr rs1 rd op) =
  ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  cbn zeta.
  assert (Hall : mscratch_decode_all op = true).
  { destruct op; [exact mscratch_decode_all_csrrw |
      exact mscratch_decode_all_csrrs | exact mscratch_decode_all_csrrc]. }
  unfold mscratch_decode_all in Hall.
  pose proof (proj1 (List.forallb_forall _ _) Hall (bv_unsigned rs1)
    (mscratch_reg_id_in_range rs1)) as Hsrc.
  pose proof (proj1 (List.forallb_forall _ _) Hsrc (bv_unsigned rd)
    (mscratch_reg_id_in_range rd)) as Hmatched.
  apply mscratch_decode_matches_sound in Hmatched. cbn zeta in Hmatched.
  now rewrite !Z_to_bv_bv_unsigned in Hmatched.
Qed.

Theorem decode_mscratch_csr_reg_agrees_any rs1 rd op :
  let csr := Z_to_bv 12 0x340 in
  let w := encode_csr_reg csr rs1 rd op in
  decode32 w = Some (I_CSRReg (vm_csrop op) rd rs1 csr) /\
  Sail.ext_decode w = ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  cbn zeta. split.
  - apply vm_decode_csr_reg.
  - apply sail_decode_mscratch_csr_reg_any.
Qed.
