From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions list.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrComposition.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_decode_instruction_eq : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

Definition sail_csr_decoded (csr : csr_addr) (src rd : reg_id)
    (imm : bool) (op : ST.csrop) : ST.instruction :=
  if imm then ST.CSRImm (csr, src, ST.Regidx rd, op)
  else ST.CSRReg (csr, ST.Regidx src, ST.Regidx rd, op).

Local Definition sail_csr_decode_check csr src rd imm op : bool :=
  match Sail.ext_decode (encode_csr_raw csr src rd imm op) with
  | ST.Interface.Ret ins => bool_decide (ins = sail_csr_decoded csr src rd imm op)
  | _ => false
  end.

Local Lemma sail_csr_decode_check_sound csr src rd imm op :
  sail_csr_decode_check csr src rd imm op = true ->
  Sail.ext_decode (encode_csr_raw csr src rd imm op) =
  ST.returnM (sail_csr_decoded csr src rd imm op).
Proof.
  unfold sail_csr_decode_check.
  destruct (Sail.ext_decode (encode_csr_raw csr src rd imm op)) as [ins|T oc k].
  - intros H. apply bool_decide_eq_true in H. now subst ins.
  - discriminate.
Qed.

Local Definition csr_decode_table {A B C D : Type} (check : A -> B -> C -> D -> bool)
    (as_ : list A) (bs : list B) (cs : list C) (ds : list D) : bool :=
  forallb (fun a => forallb (fun b => forallb (fun c => forallb (check a b c) ds) cs) bs) as_.

Local Lemma csr_decode_table_sound {A B C D : Type} (check : A -> B -> C -> D -> bool)
    as_ bs cs ds a b c d :
  csr_decode_table check as_ bs cs ds = true ->
  In a as_ -> In b bs -> In c cs -> In d ds -> check a b c d = true.
Proof.
  unfold csr_decode_table. intros H Ha Hb Hc Hd.
  pose proof (proj1 (List.forallb_forall _ _) H a Ha) as H1.
  pose proof (proj1 (List.forallb_forall _ _) H1 b Hb) as H2.
  pose proof (proj1 (List.forallb_forall _ _) H2 c Hc) as H3.
  exact (proj1 (List.forallb_forall _ _) H3 d Hd).
Qed.

(** The finite check ranges over all source fields and all six funct3
    variants for [mscratch]. Both the discarded destination and a
    writable destination are covered. *)
Local Definition sail_mscratch_field_check (rd src : Z) :=
  sail_csr_decode_check (Z_to_bv 12 0x340) (Z_to_bv 5 src) (Z_to_bv 5 rd).

Local Definition sail_mscratch_decode_check_all : bool :=
  csr_decode_table sail_mscratch_field_check [0; 1] (seqZ 0 32)
    [false; true] [ST.CSRRW; ST.CSRRS; ST.CSRRC].

Local Lemma sail_mscratch_decode_certificate : sail_mscratch_decode_check_all = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque sail_csr_decode_check.

Theorem sail_decode_mscratch_csr src rd imm op :
  (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) ->
  Sail.ext_decode (encode_csr_raw (Z_to_bv 12 0x340) src rd imm op) =
  ST.returnM (sail_csr_decoded (Z_to_bv 12 0x340) src rd imm op).
Proof.
  intros Hrd. apply sail_csr_decode_check_sound.
  assert (Hsrc : In (bv_unsigned src) (seqZ 0 32)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    pose proof (bv_unsigned_in_range 5 src) as Hrange.
    change (0 <= bv_unsigned src < 32) in Hrange. lia. }
  assert (Hrdz : In (bv_unsigned rd) [0; 1]).
  { destruct Hrd as [-> | ->]; cbn; auto. }
  assert (Himm : In imm [false; true]) by (destruct imm; simpl; auto).
  assert (Hop : In op [ST.CSRRW; ST.CSRRS; ST.CSRRC]) by (destruct op; simpl; auto).
  pose proof (csr_decode_table_sound sail_mscratch_field_check
    [0; 1] (seqZ 0 32) [false; true] [ST.CSRRW; ST.CSRRS; ST.CSRRC]
    (bv_unsigned rd) (bv_unsigned src) imm op
    sail_mscratch_decode_certificate Hrdz Hsrc Himm Hop) as H.
  unfold sail_mscratch_field_check in H.
  now rewrite !Z_to_bv_bv_unsigned in H.
Qed.

Theorem decode_mscratch_csr_reg_agrees rs1 rd op :
  (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) ->
  let csr := Z_to_bv 12 0x340 in
  let w := encode_csr_reg csr rs1 rd op in
  decode32 w = Some (I_CSRReg (vm_csrop op) rd rs1 csr) /\
  Sail.ext_decode w = ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  intros Hrd. cbn zeta. split.
  - apply vm_decode_csr_reg.
  - apply (sail_decode_mscratch_csr rs1 rd false op Hrd).
Qed.

Theorem decode_mscratch_csr_imm_agrees uimm rd op :
  (rd = Z_to_bv 5 0 \/ rd = Z_to_bv 5 1) ->
  let csr := Z_to_bv 12 0x340 in
  let w := encode_csr_imm csr uimm rd op in
  decode32 w = Some (I_CSRImm (vm_csrop op) rd uimm csr) /\
  Sail.ext_decode w = ST.returnM (ST.CSRImm (csr, uimm, ST.Regidx rd, op)).
Proof.
  intros Hrd. cbn zeta. split.
  - apply vm_decode_csr_imm.
  - apply (sail_decode_mscratch_csr uimm rd true op Hrd).
Qed.
