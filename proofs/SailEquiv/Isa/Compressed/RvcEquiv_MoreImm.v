From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield
  DecodedBaseALU ExecEquiv_Upper UpperBranchComposition RvcDecode RvcEquiv_MoreOps XRegBridge PCBridge JumpAlignment RvcAddiComposition.

Import ListNotations.
Open Scope Z_scope.

(* Shared structural facts for quadrant 1/2 immediate instructions. *)
Record rvc_ci_form (h : word16) (q f3 : Z) (rd : reg_id) (imm : bv 6) : Prop := {
  rvc_ci_form_q : bv_extract 0 2 h = Z_to_bv 2 q;
  rvc_ci_form_f3 : bv_extract 13 3 h = Z_to_bv 3 f3;
  rvc_ci_form_rd : bv_extract 7 5 h = rd;
  rvc_ci_form_imm : rvc_imm6 h = imm
}.


Record rvc_cic_form (h : word16) (q f3 : Z) (rd : reg_id) (imm : bv 6) : Prop := {
  rvc_cic_q : bv_extract 0 2 h = Z_to_bv 2 q;
  rvc_cic_f3 : bv_extract 13 3 h = Z_to_bv 3 f3;
  rvc_cic_rd : rvc_reg (bv_extract 7 3 h) = rd;
  rvc_cic_imm : rvc_imm6 h = imm
}.

Lemma vm_decode_c_srli h rd imm :
  rvc_cic_form h 1 4 rd imm ->
  bv_extract 10 2 h = Z_to_bv 2 0 ->
  decode16 h = Some (I_OpImm AluSRL rd rd (zext64 imm)).
Proof.
  intros [Hq Hf Hr Hi] Hsub. unfold rvc_imm6 in Hi. unfold decode16. rewrite Hq, Hf, Hr, Hi.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 4)) with 4.
  rewrite Hsub. change (bv_unsigned (Z_to_bv 2 0)) with 0. reflexivity.
Qed.

Lemma vm_decode_c_srai h rd imm :
  rvc_cic_form h 1 4 rd imm ->
  bv_extract 10 2 h = Z_to_bv 2 1 ->
  decode16 h = Some (I_OpImm AluSRA rd rd (zext64 imm)).
Proof.
  intros [Hq Hf Hr Hi] Hsub. unfold rvc_imm6 in Hi. unfold decode16. rewrite Hq, Hf, Hr, Hi.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 4)) with 4.
  rewrite Hsub. change (bv_unsigned (Z_to_bv 2 1)) with 1. reflexivity.
Qed.

Lemma vm_decode_c_andi h rd imm :
  rvc_cic_form h 1 4 rd imm ->
  bv_extract 10 2 h = Z_to_bv 2 2 ->
  decode16 h = Some (I_OpImm AluAND rd rd (sext64 imm)).
Proof.
  intros [Hq Hf Hr Hi] Hsub. unfold rvc_imm6 in Hi. unfold decode16. rewrite Hq, Hf, Hr, Hi.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 4)) with 4.
  rewrite Hsub. change (bv_unsigned (Z_to_bv 2 2)) with 2. reflexivity.
Qed.

Lemma vm_decode_c_slli h rd imm :
  rvc_ci_form h 2 0 rd imm ->
  decode16 h = Some (I_OpImm AluSLL rd rd (zext64 imm)).
Proof.
  intros [Hq Hf Hr Hi]. unfold rvc_imm6 in Hi. unfold decode16. rewrite Hq, Hf, Hr, Hi.
  change (bv_unsigned (Z_to_bv 2 2)) with 2.
  change (bv_unsigned (Z_to_bv 3 0)) with 0. reflexivity.
Qed.

Lemma sail_execute_c_li imm rd :
  Sail.execute (ST.C_LI (imm, ST.Regidx rd)) =
    ST.returnM (ST.ExecuteAs (ST.ITYPE
      (Sail.sign_extend' 12 imm, ST.Regidx rvc_x0, ST.Regidx rd, ST.ADDI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_li_body fallback h s imm rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_LI (imm, ST.Regidx rd)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd
      (base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rvc_x0) h)) tr.
Proof.
  intro HR. unfold execute_compressed_integer. rewrite sail_execute_c_li. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rvc_x0) h s rd HR).
Qed.

Lemma sail_execute_c_srli shamt rsd :
  Sail.execute (ST.C_SRLI (shamt, rsd)) =
  ST.returnM (ST.ExecuteAs (ST.SHIFTIOP
    (shamt, Sail.creg2reg_idx rsd, Sail.creg2reg_idx rsd, ST.SRLI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_srai shamt rsd :
  Sail.execute (ST.C_SRAI (shamt, rsd)) =
  ST.returnM (ST.ExecuteAs (ST.SHIFTIOP
    (shamt, Sail.creg2reg_idx rsd, Sail.creg2reg_idx rsd, ST.SRAI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_andi imm rsd :
  Sail.execute (ST.C_ANDI (imm, rsd)) =
  ST.returnM (ST.ExecuteAs (ST.ITYPE
    (Sail.sign_extend' 12 imm, Sail.creg2reg_idx rsd,
      Sail.creg2reg_idx rsd, ST.ANDI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_slli shamt rd :
  Sail.execute (ST.C_SLLI (shamt, rd)) =
  ST.returnM (ST.ExecuteAs (ST.SHIFTIOP (shamt, rd, rd, ST.SLLI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_srli_body fallback h s shamt r :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_SRLI (shamt, ST.Cregidx r)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r)
      (base_alu_value (BaseShift ST.SRLI shamt (rvc_reg r)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_srli. rewrite sail_creg2reg_rvc_reg.
  cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseShift ST.SRLI shamt (rvc_reg r)) h s (rvc_reg r) Hx).
Qed.

Lemma sail_execute_c_srai_body fallback h s shamt r :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_SRAI (shamt, ST.Cregidx r)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r)
      (base_alu_value (BaseShift ST.SRAI shamt (rvc_reg r)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_srai. rewrite sail_creg2reg_rvc_reg.
  cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseShift ST.SRAI shamt (rvc_reg r)) h s (rvc_reg r) Hx).
Qed.

Lemma sail_execute_c_andi_body fallback h s imm r :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_ANDI (imm, ST.Cregidx r)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s (rvc_reg r)
      (base_alu_value
        (BaseImm ST.ANDI (@Sail.sign_extend' 6 12 imm) (rvc_reg r)) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_andi. rewrite !sail_creg2reg_rvc_reg.
  cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseImm ST.ANDI (@Sail.sign_extend' 6 12 imm) (rvc_reg r))
    h s (rvc_reg r) Hx).
Qed.

Lemma sail_execute_c_slli_body fallback h s shamt rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_SLLI (shamt, ST.Regidx rd)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd
      (base_alu_value (BaseShift ST.SLLI shamt rd) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_slli. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseShift ST.SLLI shamt rd) h s rd Hx).
Qed.

Definition rvc_addi16sp_imm (h : word16) : bv 10 :=
  bv_concat 10 (bv_extract 12 1 h)
    (bv_concat 9 (bv_extract 3 2 h)
      (bv_concat 7 (bv_extract 5 1 h)
        (bv_concat 6 (bv_extract 2 1 h)
          (bv_concat 5 (bv_extract 6 1 h) (Z_to_bv 4 0))))).

Lemma vm_decode_c_addi16sp h :
  bv_extract 0 2 h = Z_to_bv 2 1 ->
  bv_extract 13 3 h = Z_to_bv 3 3 ->
  bv_extract 7 5 h = rvc_x2 ->
  bv_unsigned (rvc_addi16sp_imm h) <> 0 ->
  decode16 h = Some (I_OpImm AluADD rvc_x2 rvc_x2 (sext64 (rvc_addi16sp_imm h))).
Proof.
  intros Hq Hf Hrd Hnz. unfold rvc_addi16sp_imm in Hnz.
  unfold decode16. rewrite Hq, Hf, Hrd.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 3)) with 3.
  assert (Hrd2 : bool_decide (bv_unsigned rvc_x2 = 2) = true) by (vm_compute; reflexivity).
  rewrite Hrd2.
  rewrite (bool_decide_eq_false_2 _ Hnz). reflexivity.
Qed.

Lemma sail_execute_c_addi16sp imm :
  Sail.execute (ST.C_ADDI16SP imm) =
  ST.returnM (ST.ExecuteAs (ST.ITYPE
    (Sail.sign_extend' 12 (concat_vec imm (Ox"0")),
      ST.Regidx rvc_x2, ST.Regidx rvc_x2, ST.ADDI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_addi16sp_body fallback h s imm :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_ADDI16SP imm))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rvc_x2
      (base_alu_value
        (BaseImm ST.ADDI
          (Sail.sign_extend' 12 (concat_vec imm (Ox"0"))) rvc_x2) h)) tr.
Proof.
  intro Hx. unfold execute_compressed_integer. rewrite sail_execute_c_addi16sp. cbn beta iota zeta.
  exact (execute_base_alu_body fallback
    (BaseImm ST.ADDI (Sail.sign_extend' 12 (concat_vec imm (Ox"0"))) rvc_x2)
    h s rvc_x2 Hx).
Qed.

Lemma sail_execute_c_lui imm rd :
  Sail.execute (ST.C_LUI (imm, ST.Regidx rd)) =
  ST.returnM (ST.ExecuteAs (ST.UTYPE
    (Sail.sign_extend' 20 imm, ST.Regidx rd, ST.LUI))).
Proof. reflexivity. Qed.

Lemma sail_execute_c_lui_body fallback h s imm rd :
  R_pc h s -> R_xregs h s ->
  exists tr, sail_run (with_registers fallback)
    (execute_compressed_integer (ST.C_LUI (imm, ST.Regidx rd)))
    s Sail.RETIRE_SUCCESS
    (sail_xwrite s rd (upper_result h (Sail.sign_extend' 20 imm) ST.LUI)) tr.
Proof.
  intros Hp Hx. unfold execute_compressed_integer. rewrite sail_execute_c_lui. cbn beta iota zeta.
  exact (execute_upper_exact fallback h s (Sail.sign_extend' 20 imm) rd ST.LUI Hp Hx).
Qed.

Lemma vm_decode_c_lui h rd imm :
  rvc_ci_form h 1 3 rd imm ->
  bv_unsigned rd <> 2 ->
  bv_unsigned imm <> 0 ->
  decode16 h = Some (I_LUI rd (sext64 (bv_concat 18 imm (Z_to_bv 12 0)))).
Proof.
  intros [Hq Hf Hr Hi] Hrd Himm.
  unfold rvc_imm6 in Hi.
  unfold decode16. rewrite Hq, Hf, Hr, Hi.
  change (bv_unsigned (Z_to_bv 2 1)) with 1.
  change (bv_unsigned (Z_to_bv 3 3)) with 3.
  cbn iota.
  rewrite (bool_decide_eq_false_2 _ Hrd), (bool_decide_eq_false_2 _ Himm).
  reflexivity.
Qed.

Theorem c_slli_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 0 ->
  let rd := bv_extract 7 5 raw in
  let amount := rvc_imm6 raw in
  let value := base_alu_value (BaseShift ST.SLLI amount rd) h in
  decode16 raw = Some (I_OpImm AluSLL rd rd (zext64 amount)) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf rd amount value.
  split.
  - apply vm_decode_c_slli. now constructor.
  - destruct (sail_compressed_decode_body fallback s raw
      (ST.C_SLLI (amount, ST.Regidx rd)) (sail_xwrite s rd value)
      (sail_decode_c_slli_runs fallback s raw Hc Hq Hf)
      (sail_execute_c_slli_body fallback h s amount rd Hx)) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Theorem c_srli_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 0 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  let value := eval_alu64 AluSRL (read_xreg h rd) (zext64 imm) in
  decode16 raw = Some (I_OpImm AluSRL rd rd (zext64 imm)) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Hsub r rd imm value.
  split.
  - apply vm_decode_c_srli; [now constructor|exact Hsub].
  - pose proof (sail_execute_c_srli_body fallback h s imm r Hx) as Hbody.
    destruct (sail_compressed_decode_body fallback s raw
      (ST.C_SRLI (imm, ST.Cregidx r)) (sail_xwrite s rd value)
      (sail_decode_c_srli_runs fallback s raw Hc Hq Hf Hsub) Hbody) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Theorem c_srai_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 1 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  let value := eval_alu64 AluSRA (read_xreg h rd) (zext64 imm) in
  decode16 raw = Some (I_OpImm AluSRA rd rd (zext64 imm)) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Hsub r rd imm value.
  split.
  - apply vm_decode_c_srai; [now constructor|exact Hsub].
  - pose proof (sail_execute_c_srai_body fallback h s imm r Hx) as Hbody.
    destruct (sail_compressed_decode_body fallback s raw
      (ST.C_SRAI (imm, ST.Cregidx r)) (sail_xwrite s rd value)
      (sail_decode_c_srai_runs fallback s raw Hc Hq Hf Hsub) Hbody) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Theorem c_andi_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 2 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  let value := eval_alu64 AluAND (read_xreg h rd) (sext64 imm) in
  decode16 raw = Some (I_OpImm AluAND rd rd (sext64 imm)) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hx Hc Hq Hf Hsub r rd imm value.
  split.
  - apply vm_decode_c_andi; [now constructor|exact Hsub].
  - pose proof (sail_execute_c_andi_body fallback h s imm r Hx) as Hbody.
    cbn [base_alu_value] in Hbody. rewrite <- sext64_sign_extend12 in Hbody.
    destruct (sail_compressed_decode_body fallback s raw
      (ST.C_ANDI (imm, ST.Cregidx r)) (sail_xwrite s rd value)
      (sail_decode_c_andi_runs fallback s raw Hc Hq Hf Hsub) Hbody) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Lemma rvc_addi16sp_imm_layout (raw : word16) :
  rvc_addi16sp_imm raw = bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0).
Proof.
  apply bv_eq. unfold rvc_addi16sp_imm, rvc_addi16sp_imm6.
  repeat rewrite bv_concat_unsigned by reflexivity.
  change (bv_unsigned (Z_to_bv 4 0)) with 0.
  repeat rewrite Z.lor_0_r.
  repeat rewrite Z.shiftl_lor.
  repeat rewrite Z.shiftl_shiftl by lia.
  repeat rewrite <- Z.lor_assoc.
  reflexivity.
Qed.

Theorem c_addi16sp_decode_execute_agrees fallback h s raw :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 3 ->
  bv_extract 7 5 raw = rvc_x2 ->
  bv_unsigned (rvc_addi16sp_imm6 raw) <> 0 ->
  let imm := sext64 (rvc_addi16sp_imm raw) in
  let value := eval_alu64 AluADD (read_xreg h rvc_x2) imm in
  decode16 raw = Some (I_OpImm AluADD rvc_x2 rvc_x2 imm) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rvc_x2 value) tr /\
    R_xregs (write_xreg h rvc_x2 value) (sail_xwrite s rvc_x2 value).
Proof.
  intros Hx Hc Hq Hf Hrd Hnz imm value.
  split.
  - apply vm_decode_c_addi16sp; try assumption.
    rewrite rvc_addi16sp_imm_layout.
    rewrite (concat_unsigned_add 6 4).
    change (bv_unsigned (rvc_addi16sp_imm6 raw) * 16 + 0 <> 0). lia.
  - pose proof (sail_execute_c_addi16sp_body fallback h s
      (rvc_addi16sp_imm6 raw) Hx) as Hbody.
    assert (Hv : base_alu_value (BaseImm ST.ADDI (Sail.sign_extend' 12
      (@concat_vec 6 4 (rvc_addi16sp_imm6 raw) (Ox"0"))) rvc_x2) h = value).
    { unfold value, imm. cbn [base_alu_value].
      rewrite rvc_addi16sp_imm_layout.
      change (eval_alu64 AluADD (read_xreg h rvc_x2)
        (sext64 (bv_sign_extend 12 (bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0)))) =
        eval_alu64 AluADD (read_xreg h rvc_x2)
        (sext64 (bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0)))).
      unfold sext64. f_equal. apply bv_eq.
      rewrite !bv_sign_extend_unsigned, bv_sign_extend_signed by lia.
      reflexivity. }
    rewrite Hv in Hbody.
    destruct (sail_compressed_decode_body fallback s raw
      (ST.C_ADDI16SP (rvc_addi16sp_imm6 raw)) (sail_xwrite s rvc_x2 value)
      (sail_decode_c_addi16sp_runs fallback s raw Hc Hq Hf Hrd Hnz) Hbody) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.

Local Lemma bv_swrap_lui_scale n x :
  (0 < n)%N ->
  bv_swrap (n + 12) (x * 4096) = bv_swrap n x * 4096.
Proof.
  intro Hn.
  assert (Hz : 1 <= Z.of_N n) by lia.
  assert (Hmod : bv_modulus (n + 12) = bv_modulus n * 4096).
  { unfold bv_modulus. rewrite N2Z.inj_add, Z.pow_add_r by lia. reflexivity. }
  assert (Hhalf : bv_half_modulus (n + 12) = bv_half_modulus n * 4096).
  { unfold bv_half_modulus. rewrite Hmod.
    assert (Hpow : bv_modulus n = 2 ^ (Z.of_N n - 1) * 2).
    { unfold bv_modulus. replace (Z.of_N n) with ((Z.of_N n - 1) + 1) at 1 by lia.
      rewrite Z.pow_add_r by lia. reflexivity. }
    rewrite Hpow.
    replace (2 ^ (Z.of_N n - 1) * 2 * 4096)
      with ((2 ^ (Z.of_N n - 1) * 4096) * 2) by ring.
    now rewrite !Z.div_mul by lia. }
  unfold bv_swrap, bv_wrap. rewrite Hmod, Hhalf.
  replace (x * 4096 + bv_half_modulus n * 4096)
    with ((x + bv_half_modulus n) * 4096) by ring.
  rewrite Z.mul_mod_distr_r by (unfold bv_modulus; try apply Z.pow_nonzero; lia).
  ring.
Qed.

Lemma c_lui_signed_value (imm : bv 6) :
  upper_imm (@Sail.sign_extend' 6 20 imm) =
  sext64 (bv_concat 18 imm (Z_to_bv 12 0)).
Proof.
  change (sext64 (bv_concat 32 (bv_sign_extend 20 imm) (Z_to_bv 12 0)) =
    sext64 (bv_concat 18 imm (Z_to_bv 12 0))).
  unfold sext64. apply bv_eq. rewrite !bv_sign_extend_unsigned.
  f_equal. unfold bv_signed at 1 2.
  rewrite (concat_unsigned_add 20 12), (concat_unsigned_add 6 12).
  change (bv_swrap (20 + 12) (bv_unsigned (bv_sign_extend 20 imm) * 4096 + 0) =
    bv_swrap (6 + 12) (bv_unsigned imm * 4096 + 0)).
  rewrite !Z.add_0_r, !bv_swrap_lui_scale by lia.
  rewrite bv_sign_extend_unsigned, bv_swrap_wrap.
  rewrite bv_swrap_small by
    (pose proof (bv_signed_in_range 6 imm ltac:(discriminate)) as H;
     change (-32 <= bv_signed imm < 32) in H;
     change (-524288 <= bv_signed imm < 524288); lia).
  reflexivity.
Qed.

Theorem c_lui_decode_execute_agrees fallback h s raw :
  R_pc h s ->
  R_xregs h s ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 3 ->
  bv_unsigned (bv_extract 7 5 raw) <> 2 ->
  bv_unsigned (rvc_imm6 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  let value := sext64 (bv_concat 18 imm (Z_to_bv 12 0)) in
  decode16 raw = Some (I_LUI rd value) /\
  exists tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode_compressed raw) execute_compressed_integer)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) tr /\
    R_xregs (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hp Hx Hc Hq Hf Hrd Hnz rd imm value.
  split.
  - apply vm_decode_c_lui; try assumption. now constructor.
  - pose proof (sail_execute_c_lui_body fallback h s imm rd Hp Hx) as Hbody.
    cbn [upper_result] in Hbody. rewrite c_lui_signed_value in Hbody.
    destruct (sail_compressed_decode_body fallback s raw
      (ST.C_LUI (imm, ST.Regidx rd)) (sail_xwrite s rd value)
      (sail_decode_c_lui_runs fallback s raw rd Hc Hq Hf eq_refl Hrd Hnz) Hbody) as [tr Hrun].
    exists tr. split; [exact Hrun|now apply R_xregs_write].
Qed.
