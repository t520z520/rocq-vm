From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Hart IntArith Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ExecEquiv_Op RvcDecode RvcEquiv_MoreOps DecodedBaseALU JumpAlignment.

Open Scope Z_scope.

(* The compressed register ALU wrappers lower to the ordinary RV64 RTYPE
   dispatcher.  These equations are the reusable boundary for both body-level
   and full run_hart proofs. *)

Lemma execute_c_xor_lowering (rsd rs2 : ST.cregidx) :
  Sail.execute_C_XOR rsd rs2 =
  ST.ExecuteAs (ST.RTYPE
    (Sail.creg2reg_idx rs2, Sail.creg2reg_idx rsd,
     Sail.creg2reg_idx rsd, ST.XOR)).
Proof. reflexivity. Qed.

Lemma execute_c_sub_lowering (rsd rs2 : ST.cregidx) :
  Sail.execute_C_SUB rsd rs2 =
  ST.ExecuteAs (ST.RTYPE
    (Sail.creg2reg_idx rs2, Sail.creg2reg_idx rsd,
     Sail.creg2reg_idx rsd, ST.SUB)).
Proof. reflexivity. Qed.

Lemma execute_c_or_lowering (rsd rs2 : ST.cregidx) :
  Sail.execute_C_OR rsd rs2 =
  ST.ExecuteAs (ST.RTYPE
    (Sail.creg2reg_idx rs2, Sail.creg2reg_idx rsd,
     Sail.creg2reg_idx rsd, ST.OR)).
Proof. reflexivity. Qed.

Lemma execute_c_and_lowering (rsd rs2 : ST.cregidx) :
  Sail.execute_C_AND rsd rs2 =
  ST.ExecuteAs (ST.RTYPE
    (Sail.creg2reg_idx rs2, Sail.creg2reg_idx rsd,
     Sail.creg2reg_idx rsd, ST.AND)).
Proof. reflexivity. Qed.

Lemma execute_c_add_lowering (rsd rs2 : ST.regidx) :
  Sail.execute_C_ADD rsd rs2 =
  ST.ExecuteAs (ST.RTYPE (rs2, rsd, rsd, ST.ADD)).
Proof. reflexivity. Qed.

Lemma execute_c_mv_lowering (rd rs2 : ST.regidx) :
  Sail.execute_C_MV rd rs2 =
  ST.ExecuteAs (ST.RTYPE (rs2, Sail.zreg, rd, ST.ADD)).
Proof. reflexivity. Qed.

(* Structural decoder correspondence for the two quadrant-10 register forms. *)
Lemma vm_decode_c_mv h :
  bv_unsigned (bv_extract 0 2 h) = 2 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_bit h 12 = false ->
  bool_decide (bv_unsigned (bv_extract 2 5 h) = 0) = false ->
  decode16 h = Some (I_Op AluADD (bv_extract 7 5 h) rvc_x0
    (bv_extract 2 5 h)).
Proof.
  intros Hq Hf Hb Hrs. unfold decode16.
  rewrite Hq, Hf, Hb, Hrs. reflexivity.
Qed.

Lemma vm_decode_c_add h :
  bv_unsigned (bv_extract 0 2 h) = 2 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_bit h 12 = true ->
  bool_decide (bv_unsigned (bv_extract 2 5 h) = 0) = false ->
  decode16 h = Some (I_Op AluADD (bv_extract 7 5 h) (bv_extract 7 5 h)
    (bv_extract 2 5 h)).
Proof.
  intros Hq Hf Hb Hrs. unfold decode16.
  rewrite Hq, Hf, Hb, Hrs. reflexivity.
Qed.

(* The four quadrant-01 ALU forms share a single structural premise. *)
Lemma vm_decode_c_arith h alu f2 :
  bv_unsigned (bv_extract 0 2 h) = 1 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_unsigned (bv_extract 10 2 h) = 3 ->
  bv_bit h 12 = false ->
  bv_unsigned (bv_extract 5 2 h) = f2 ->
  (f2 = 0 /\ alu = AluSUB \/ f2 = 1 /\ alu = AluXOR \/
   f2 = 2 /\ alu = AluOR \/ f2 = 3 /\ alu = AluAND) ->
  decode16 h = Some (I_Op alu (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))).
Proof.
  intros Hq Hf Hsub Hb Hf2 Hcase.
  unfold decode16. rewrite Hq, Hf, Hsub, Hb, Hf2.
  destruct Hcase as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]];
    reflexivity.
Qed.

Corollary vm_decode_c_sub h :
  bv_unsigned (bv_extract 0 2 h) = 1 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_unsigned (bv_extract 10 2 h) = 3 -> bv_bit h 12 = false ->
  bv_unsigned (bv_extract 5 2 h) = 0 ->
  decode16 h = Some (I_Op AluSUB (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))).
Proof.
  intros Hq Hf Hsub Hb Hf2.
  eapply (vm_decode_c_arith h AluSUB 0); try assumption.
  left; split; [reflexivity | reflexivity].
Qed.

Corollary vm_decode_c_xor h :
  bv_unsigned (bv_extract 0 2 h) = 1 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_unsigned (bv_extract 10 2 h) = 3 -> bv_bit h 12 = false ->
  bv_unsigned (bv_extract 5 2 h) = 1 ->
  decode16 h = Some (I_Op AluXOR (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))).
Proof.
  intros Hq Hf Hsub Hb Hf2.
  eapply (vm_decode_c_arith h AluXOR 1); try assumption.
  right; left; split; [reflexivity | reflexivity].
Qed.

Corollary vm_decode_c_or h :
  bv_unsigned (bv_extract 0 2 h) = 1 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_unsigned (bv_extract 10 2 h) = 3 -> bv_bit h 12 = false ->
  bv_unsigned (bv_extract 5 2 h) = 2 ->
  decode16 h = Some (I_Op AluOR (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))).
Proof.
  intros Hq Hf Hsub Hb Hf2.
  eapply (vm_decode_c_arith h AluOR 2); try assumption.
  right; right; left; split; [reflexivity | reflexivity].
Qed.

Corollary vm_decode_c_and h :
  bv_unsigned (bv_extract 0 2 h) = 1 ->
  bv_unsigned (bv_extract 13 3 h) = 4 ->
  bv_unsigned (bv_extract 10 2 h) = 3 -> bv_bit h 12 = false ->
  bv_unsigned (bv_extract 5 2 h) = 3 ->
  decode16 h = Some (I_Op AluAND (rvc_reg (bv_extract 7 3 h))
    (rvc_reg (bv_extract 7 3 h)) (rvc_reg (bv_extract 2 3 h))).
Proof.
  intros Hq Hf Hsub Hb Hf2.
  eapply (vm_decode_c_arith h AluAND 3); try assumption.
  right; right; right; split; [reflexivity | reflexivity].
Qed.

(* Compressed register indices expand by setting bit 3, exactly as the
   handwritten decoder's rvc_reg does. *)
Lemma sail_execute_c_xor rsd rs2 :
  Sail.execute (ST.C_XOR (rsd, rs2)) =
  ST.returnM (Sail.execute_C_XOR rsd rs2).
Proof. reflexivity. Qed.
Lemma sail_execute_c_sub rsd rs2 :
  Sail.execute (ST.C_SUB (rsd, rs2)) =
  ST.returnM (Sail.execute_C_SUB rsd rs2).
Proof. reflexivity. Qed.
Lemma sail_execute_c_or rsd rs2 :
  Sail.execute (ST.C_OR (rsd, rs2)) =
  ST.returnM (Sail.execute_C_OR rsd rs2).
Proof. reflexivity. Qed.
Lemma sail_execute_c_and rsd rs2 :
  Sail.execute (ST.C_AND (rsd, rs2)) =
  ST.returnM (Sail.execute_C_AND rsd rs2).
Proof. reflexivity. Qed.
Lemma sail_execute_c_add rd rs2 :
  Sail.execute (ST.C_ADD (rd, rs2)) =
  ST.returnM (Sail.execute_C_ADD rd rs2).
Proof. reflexivity. Qed.
Lemma sail_execute_c_mv rd rs2 :
  Sail.execute (ST.C_MV (rd, rs2)) =
  ST.returnM (Sail.execute_C_MV rd rs2).
Proof. reflexivity. Qed.

(* Each compressed wrapper plus its RTYPE body agrees with the real base ALU
   body; the same theorem can then be reused in larger hart macros. *)
Lemma sail_execute_c_xor_body fallback h s r1 r2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_XOR (ST.Cregidx r1, ST.Cregidx r2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r1)
      (base_alu_value (BaseReg ST.XOR (rvc_reg r1) (rvc_reg r2)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_xor, execute_c_xor_lowering.
  rewrite !sail_creg2reg_rvc_reg. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseReg ST.XOR (rvc_reg r1) (rvc_reg r2)) h s (rvc_reg r1) Hx).
Qed.

Lemma sail_execute_c_sub_body fallback h s r1 r2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_SUB (ST.Cregidx r1, ST.Cregidx r2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r1)
      (base_alu_value (BaseReg ST.SUB (rvc_reg r1) (rvc_reg r2)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_sub, execute_c_sub_lowering.
  rewrite !sail_creg2reg_rvc_reg. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseReg ST.SUB (rvc_reg r1) (rvc_reg r2)) h s (rvc_reg r1) Hx).
Qed.

Lemma sail_execute_c_or_body fallback h s r1 r2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_OR (ST.Cregidx r1, ST.Cregidx r2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r1)
      (base_alu_value (BaseReg ST.OR (rvc_reg r1) (rvc_reg r2)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_or, execute_c_or_lowering.
  rewrite !sail_creg2reg_rvc_reg. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseReg ST.OR (rvc_reg r1) (rvc_reg r2)) h s (rvc_reg r1) Hx).
Qed.

Lemma sail_execute_c_and_body fallback h s r1 r2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_AND (ST.Cregidx r1, ST.Cregidx r2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r1)
      (base_alu_value (BaseReg ST.AND (rvc_reg r1) (rvc_reg r2)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_and, execute_c_and_lowering.
  rewrite !sail_creg2reg_rvc_reg. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseReg ST.AND (rvc_reg r1) (rvc_reg r2)) h s (rvc_reg r1) Hx).
Qed.

Lemma sail_execute_c_add_body fallback h s rd rs2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_ADD (ST.Regidx rd, ST.Regidx rs2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (base_alu_value (BaseReg ST.ADD rd rs2) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_add, execute_c_add_lowering. cbn beta iota zeta.
  exact (execute_base_alu_body fallback (BaseReg ST.ADD rd rs2) h s rd Hx).
Qed.

Lemma sail_execute_c_mv_body fallback h s rd rs2 :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_MV (ST.Regidx rd, ST.Regidx rs2)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (base_alu_value (BaseReg ST.ADD rvc_x0 rs2) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_mv, execute_c_mv_lowering. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseReg ST.ADD rvc_x0 rs2) h s rd Hx).
Qed.

Theorem c_mv_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 12 4 raw = Z_to_bv 4 8 ->
  bv_unsigned (bv_extract 2 5 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let rs2 := bv_extract 2 5 raw in
  let value := base_alu_value (BaseReg ST.ADD rvc_x0 rs2) h in
  decode16 raw = Some (I_Op AluADD rd rvc_x0 rs2) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Htop Hrs rd rs2 value.
  split.
  - apply vm_decode_c_mv.
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite rvc_bit12_of_opcode, Htop.
    + now apply bool_decide_eq_false_2.
  - destruct (sail_compressed_decode_body fallback s raw
      (ST.C_MV (ST.Regidx rd, ST.Regidx rs2)) (sail_xwrite s rd value)
      (sail_decode_c_mv_runs fallback s raw Hc Hq Hf Htop Hrs)
      (sail_execute_c_mv_body fallback h s rd rs2 Hx)) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Theorem c_add_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 12 4 raw = Z_to_bv 4 9 ->
  bv_unsigned (bv_extract 2 5 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let rs2 := bv_extract 2 5 raw in
  let value := base_alu_value (BaseReg ST.ADD rd rs2) h in
  decode16 raw = Some (I_Op AluADD rd rd rs2) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Htop Hrs rd rs2 value.
  split.
  - apply vm_decode_c_add.
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite rvc_bit12_of_opcode, Htop.
    + now apply bool_decide_eq_false_2.
  - destruct (sail_compressed_decode_body fallback s raw
      (ST.C_ADD (ST.Regidx rd, ST.Regidx rs2)) (sail_xwrite s rd value)
      (sail_decode_c_add_runs fallback s raw Hc Hq Hf Htop Hrs)
      (sail_execute_c_add_body fallback h s rd rs2 Hx)) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Lemma rvc_c_arith_bit12 (raw : word16) :
  bv_extract 10 6 raw = Z_to_bv 6 35 ->
  bv_bit raw 12 = false.
Proof.
  intro Htop.
  assert (Hb : bv_bit raw 12 = bv_bit (bv_extract 10 6 raw) 2).
  { unfold bv_bit. rewrite bv_extract_unsigned, bv_wrap_spec by discriminate || lia.
    rewrite bool_decide_eq_true_2 by reflexivity.
    cbn [andb]. rewrite Z.shiftr_spec by discriminate || lia.
    reflexivity. }
  now rewrite Hb, Htop.
Qed.

Theorem c_reg_alu_decode_execute_agrees fallback h s raw subop :
  subop = 0 \/ subop = 1 \/ subop = 2 \/ subop = 3 ->
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 3 ->
  bv_extract 10 6 raw = Z_to_bv 6 35 ->
  bv_extract 5 2 raw = Z_to_bv 2 subop ->
  let rd := rvc_reg (bv_extract 7 3 raw) in
  let rs2 := rvc_reg (bv_extract 2 3 raw) in
  let op := match subop with 0 => AluSUB | 1 => AluXOR | 2 => AluOR | _ => AluAND end in
  let value := eval_alu64 op (read_xreg h rd) (read_xreg h rs2) in
  decode16 raw = Some (I_Op op rd rd rs2) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hcase Hx Hc Hq Hf Hsub Htop Hfun rd rs2 op value.
  split.
  - eapply vm_decode_c_arith with (f2 := subop).
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite Hsub.
    + now apply rvc_c_arith_bit12.
    + destruct Hcase as [-> | [-> | [-> | ->]]]; now rewrite Hfun.
    + destruct Hcase as [-> | [-> | [-> | ->]]]; auto.
  - pose proof (sail_decode_c_reg_alu_runs fallback s raw subop
      Hcase Hc Hq Hf Hsub Htop Hfun) as Hdecode.
    destruct Hcase as [-> | [-> | [-> | ->]]].
    all: assert (Hbody : exists te, sail_run (with_registers fallback)
      (execute_compressed_integer _)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) te)
      by first [exact (sail_execute_c_sub_body fallback h s _ _ Hx)
               | exact (sail_execute_c_xor_body fallback h s _ _ Hx)
               | exact (sail_execute_c_or_body fallback h s _ _ Hx)
               | exact (sail_execute_c_and_body fallback h s _ _ Hx)].
    all: destruct (sail_compressed_decode_body fallback s raw _ _ Hdecode Hbody)
      as [tr Hrun]; exists tr; split; [exact Hrun|now apply R_xregs_write].
Qed.
