(** * A bit-level classifier for the checked base integer ALU encodings *)
From Stdlib Require Import List.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge
  DecodedBaseALU RvcBaseHalfwordFamilies
  DecodeEquiv_OpImm DecodeEquiv_Op DecodeEquiv_OpW DecodeEquiv_ShiftImm.

Import ListNotations.

Local Definition scalar_base_alu_candidates (raw : word32) : list BaseALU :=
  let rs1 := bv_extract 15 5 raw in
  let rs2 := bv_extract 20 5 raw in
  let imm := bv_extract 20 12 raw in
  let shift := bv_extract 20 6 raw in
  map (fun op => BaseImm op imm rs1) [ST.ADDI; ST.SLTI; ST.SLTIU; ST.XORI; ST.ORI; ST.ANDI] ++
  map (fun op => BaseReg op rs1 rs2)
    [ST.ADD; ST.SUB; ST.SLL; ST.SLT; ST.SLTU; ST.XOR; ST.SRL; ST.SRA; ST.OR; ST.AND] ++
  map (fun op => BaseRegW op rs1 rs2) [ST.ADDW; ST.SUBW; ST.SLLW; ST.SRLW; ST.SRAW] ++
  map (fun op => BaseShift op shift rs1) [ST.SLLI; ST.SRLI; ST.SRAI] ++
  map (fun op => BaseShiftW op rs2 rs1) [ST.SLLIW; ST.SRLIW; ST.SRAIW] ++
  [BaseAddIW imm rs1].

Definition scalar_base_alu_classify (raw : word32) : option (BaseALU * reg_id) :=
  let rd := bv_extract 7 5 raw in
  option_map (fun c => (c, rd))
    (find (fun c => bool_decide (raw = encode_base_alu c rd)) (scalar_base_alu_candidates raw)).

Theorem scalar_base_alu_classify_sound raw c rd :
  scalar_base_alu_classify raw = Some (c, rd) ->
  raw = encode_base_alu c rd.
Proof.
  unfold scalar_base_alu_classify.
  destruct (find _ _) as [found |] eqn:Hfind; [|discriminate].
  intro Hsome. inversion Hsome; subst found rd.
  apply find_some in Hfind as [_ Htest].
  now apply bool_decide_eq_true in Htest.
Qed.

Local Lemma scalar_base_alu_candidate_encoded c rd :
  let raw := encode_base_alu c rd in
  bv_extract 7 5 raw = rd /\ In c (scalar_base_alu_candidates raw).
Proof.
  destruct c; unfold scalar_base_alu_candidates; cbn [encode_base_alu].
  - rewrite encode_opimm_rd, encode_opimm_rs, encode_opimm_immediate.
    split; [reflexivity|]. apply in_or_app. left.
    apply in_map_iff. exists op. split; [reflexivity|]. destruct op; simpl; tauto.
  - rewrite encode_op_rd, encode_op_rs1, encode_op_rs2.
    split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left.
    apply in_map_iff. exists op. split; [reflexivity|]. destruct op; simpl; tauto.
  - rewrite encode_opw_rd, encode_opw_rs1, encode_opw_rs2.
    split; [reflexivity|]. do 2 (apply in_or_app; right). apply in_or_app. left.
    apply in_map_iff. exists op. split; [reflexivity|]. destruct op; simpl; tauto.
  - rewrite encode_shiftimm_rd, encode_shiftimm_rs, encode_shiftimm_shamt.
    split; [reflexivity|]. do 3 (apply in_or_app; right). apply in_or_app. left.
    apply in_map_iff. exists op. split; [reflexivity|]. destruct op; simpl; tauto.
  - rewrite encode_shiftimm32_rd, encode_shiftimm32_rs, encode_shiftimm32_shamt.
    split; [reflexivity|]. do 4 (apply in_or_app; right). apply in_or_app. left.
    apply in_map_iff. exists op. split; [reflexivity|]. destruct op; simpl; tauto.
  - rewrite encode_addiw_rd, encode_addiw_rs, encode_addiw_immediate.
    split; [reflexivity|]. do 5 (apply in_or_app; right). now left.
Qed.

Theorem scalar_base_alu_classify_complete raw :
  (exists c rd, raw = encode_base_alu c rd) ->
  exists c rd, scalar_base_alu_classify raw = Some (c, rd).
Proof.
  intros (c & rd & ->).
  unfold scalar_base_alu_classify.
  destruct (scalar_base_alu_candidate_encoded c rd) as [Hrd Hin].
  rewrite Hrd.
  destruct (find _ _) as [found |] eqn:Hfind.
  - now exists found, rd.
  - pose proof (@List.find_none _ _ _ Hfind c Hin) as Hmissing.
    cbv beta in Hmissing.
    apply bool_decide_eq_false in Hmissing. exfalso. exact (Hmissing eq_refl).
Qed.
