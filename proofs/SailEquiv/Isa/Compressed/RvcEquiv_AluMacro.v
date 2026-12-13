From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Decode Hart IntArith FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  Bitfield JumpAlignment RamReadAdapter RvcDecode DecodedBaseALU RvcAddiComposition
  RvcAddiFullComposition RvcHalfwordComposition SailMacro SeqMacro ClockBridge
  ActiveOpImm SailIrqUpdate RamChunks BareFetch ExecEquiv_Upper RvcEquiv_MoreOps RvcEquiv_MoreImm RvcEquiv_MoreReg.

Open Scope Z_scope.

(** The instruction-specific obligations shared by the two Bare fetch paths. *)
Record rvc_alu_encoding (raw : word16) (ins : ST.instruction)
    (body : RvcIntegerBody) (rd : reg_id) : Prop := {
  rvc_alu_is_compressed : is_compressed raw = true;
  rvc_alu_vm_decode : decode16 raw = Some (vm_rvc_body body rd);
  rvc_alu_sail_decode : forall s, sail_misa_c_enabled s ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed raw) s ins s tr;
  rvc_alu_lowering : Sail.execute ins = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd));
}.

Local Ltac prove_compressed Hq := unfold is_compressed; now rewrite Hq.

Lemma rvc_c_slli_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 0 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_SLLI (imm, ST.Regidx rd))
    (RvcBaseALU (BaseShift ST.SLLI imm rd)) rd.
Proof.
  intros Hq Hf rd imm. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body vm_base_alu]. apply vm_decode_c_slli. now constructor.
  - intros s Hc. exact (sail_decode_c_slli_runs reject_effects s raw Hc Hq Hf).
  - reflexivity.
Qed.

Lemma rvc_c_srli_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 0 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_SRLI (imm, ST.Cregidx r))
    (RvcBaseALU (BaseShift ST.SRLI imm rd)) rd.
Proof.
  intros Hq Hf Hsub r rd imm. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body vm_base_alu]. apply vm_decode_c_srli; [now constructor|exact Hsub].
  - intros s Hc. exact (sail_decode_c_srli_runs reject_effects s raw Hc Hq Hf Hsub).
  - now rewrite sail_execute_c_srli, !sail_creg2reg_rvc_reg.
Qed.

Lemma rvc_c_srai_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 1 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_SRAI (imm, ST.Cregidx r))
    (RvcBaseALU (BaseShift ST.SRAI imm rd)) rd.
Proof.
  intros Hq Hf Hsub r rd imm. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body vm_base_alu]. apply vm_decode_c_srai; [now constructor|exact Hsub].
  - intros s Hc. exact (sail_decode_c_srai_runs reject_effects s raw Hc Hq Hf Hsub).
  - now rewrite sail_execute_c_srai, !sail_creg2reg_rvc_reg.
Qed.

Lemma rvc_c_andi_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 2 ->
  let r := bv_extract 7 3 raw in
  let rd := rvc_reg r in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_ANDI (imm, ST.Cregidx r))
    (RvcBaseALU (BaseImm ST.ANDI (@Sail.sign_extend' 6 12 imm) rd)) rd.
Proof.
  intros Hq Hf Hsub r rd imm. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body vm_base_alu]. rewrite <- sext64_sign_extend12. apply vm_decode_c_andi; [now constructor|exact Hsub].
  - intros s Hc. exact (sail_decode_c_andi_runs reject_effects s raw Hc Hq Hf Hsub).
  - now rewrite sail_execute_c_andi, !sail_creg2reg_rvc_reg.
Qed.

Lemma rvc_c_mv_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 12 4 raw = Z_to_bv 4 8 ->
  bv_unsigned (bv_extract 2 5 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let rs2 := bv_extract 2 5 raw in
  rvc_alu_encoding raw (ST.C_MV (ST.Regidx rd, ST.Regidx rs2))
    (RvcBaseALU (BaseReg ST.ADD rvc_x0 rs2)) rd.
Proof.
  intros Hq Hf Htop Hrs rd rs2. constructor.
  - prove_compressed Hq.
  - apply vm_decode_c_mv.
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite rvc_bit12_of_opcode, Htop.
    + now apply bool_decide_eq_false_2.
  - intros s Hc. exact (sail_decode_c_mv_runs reject_effects s raw Hc Hq Hf Htop Hrs).
  - reflexivity.
Qed.

Lemma rvc_c_add_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 2 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 12 4 raw = Z_to_bv 4 9 ->
  bv_unsigned (bv_extract 2 5 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let rs2 := bv_extract 2 5 raw in
  rvc_alu_encoding raw (ST.C_ADD (ST.Regidx rd, ST.Regidx rs2))
    (RvcBaseALU (BaseReg ST.ADD rd rs2)) rd.
Proof.
  intros Hq Hf Htop Hrs rd rs2. constructor.
  - prove_compressed Hq.
  - apply vm_decode_c_add.
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite rvc_bit12_of_opcode, Htop.
    + now apply bool_decide_eq_false_2.
  - intros s Hc. exact (sail_decode_c_add_runs reject_effects s raw Hc Hq Hf Htop Hrs).
  - reflexivity.
Qed.

Lemma rvc_c_li_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 2 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_LI (imm, ST.Regidx rd))
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rvc_x0)) rd.
Proof.
  intros Hq Hf rd imm. constructor.
  - prove_compressed Hq.
  - unfold rd, imm. cbn [vm_rvc_body vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_li.
  - intros s Hc. now apply sail_decode_c_li_runs.
  - reflexivity.
Qed.

Lemma rvc_c_addi4spn_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 0 ->
  bv_extract 13 3 raw = Z_to_bv 3 0 ->
  rvc_addi4spn_imm8 raw <> Z_to_bv 8 0 ->
  let r := bv_extract 2 3 raw in
  rvc_alu_encoding raw (ST.C_ADDI4SPN (ST.Cregidx r, rvc_addi4spn_imm8 raw))
    (RvcBaseALU (BaseImm ST.ADDI (bv_zero_extend 12 (rvc_addi4spn_offset raw)) rvc_x2)) (rvc_reg r).
Proof.
  intros Hq Hf Hnz r. constructor.
  - prove_compressed Hq.
  - unfold r. cbn [vm_rvc_body vm_base_alu]. rewrite c_addi4spn_extend_offset.
    now apply vm_decode_c_addi4spn_offset.
  - intros s Hc. now apply sail_decode_c_addi4spn_runs.
  - apply c_addi4spn_base.
Qed.

Lemma rvc_c_addi16sp_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 3 ->
  bv_extract 7 5 raw = rvc_x2 ->
  bv_unsigned (rvc_addi16sp_imm6 raw) <> 0 ->
  rvc_alu_encoding raw (ST.C_ADDI16SP (rvc_addi16sp_imm6 raw))
    (RvcBaseALU (BaseImm ST.ADDI (bv_sign_extend 12
      (bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0))) rvc_x2)) rvc_x2.
Proof.
  intros Hq Hf Hrd Hnz. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body vm_base_alu].
    assert (Himm : sext64 (bv_sign_extend 12
      (bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0))) =
      sext64 (rvc_addi16sp_imm raw)).
    { rewrite rvc_addi16sp_imm_layout. unfold sext64. apply bv_eq.
      rewrite !bv_sign_extend_unsigned, bv_sign_extend_signed by lia.
      reflexivity. }
    rewrite Himm. apply vm_decode_c_addi16sp; try assumption.
    rewrite rvc_addi16sp_imm_layout, (concat_unsigned_add 6 4).
    change (bv_unsigned (rvc_addi16sp_imm6 raw) * 16 + 0 <> 0). lia.
  - intros s Hc. now apply sail_decode_c_addi16sp_runs.
  - reflexivity.
Qed.

Lemma rvc_c_reg_alu_encoding raw subop :
  subop = 0 \/ subop = 1 \/ subop = 2 \/ subop = 3 ->
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 4 ->
  bv_extract 10 2 raw = Z_to_bv 2 3 ->
  bv_extract 10 6 raw = Z_to_bv 6 35 ->
  bv_extract 5 2 raw = Z_to_bv 2 subop ->
  let r1 := bv_extract 7 3 raw in
  let r2 := bv_extract 2 3 raw in
  let args := (ST.Cregidx r1, ST.Cregidx r2) in
  let ins := match subop with
    | 0 => ST.C_SUB args | 1 => ST.C_XOR args | 2 => ST.C_OR args | _ => ST.C_AND args
    end in
  let op := match subop with
    | 0 => ST.SUB | 1 => ST.XOR | 2 => ST.OR | _ => ST.AND
    end in
  rvc_alu_encoding raw ins (RvcBaseALU (BaseReg op (rvc_reg r1) (rvc_reg r2))) (rvc_reg r1).
Proof.
  intros Hcase Hq Hf Hsub Htop Hfun r1 r2 args ins op. constructor.
  - prove_compressed Hq.
  - unfold r1, r2. cbn [vm_rvc_body vm_base_alu].
    eapply vm_decode_c_arith with (f2 := subop).
    + now rewrite Hq.
    + now rewrite Hf.
    + now rewrite Hsub.
    + now apply rvc_c_arith_bit12.
    + destruct Hcase as [-> | [-> | [-> | ->]]]; now rewrite Hfun.
    + destruct Hcase as [-> | [-> | [-> | ->]]]; auto.
  - intros s Hc. now apply sail_decode_c_reg_alu_runs.
  - unfold ins, args, op. destruct Hcase as [-> | [-> | [-> | ->]]];
      cbn beta iota;
      first [rewrite sail_execute_c_sub, execute_c_sub_lowering
            |rewrite sail_execute_c_xor, execute_c_xor_lowering
            |rewrite sail_execute_c_or, execute_c_or_lowering
            |rewrite sail_execute_c_and, execute_c_and_lowering];
      now rewrite !sail_creg2reg_rvc_reg.
Qed.

Lemma rvc_c_lui_encoding raw :
  bv_extract 0 2 raw = Z_to_bv 2 1 ->
  bv_extract 13 3 raw = Z_to_bv 3 3 ->
  bv_unsigned (bv_extract 7 5 raw) <> 2 ->
  bv_unsigned (rvc_imm6 raw) <> 0 ->
  let rd := bv_extract 7 5 raw in
  let imm := rvc_imm6 raw in
  rvc_alu_encoding raw (ST.C_LUI (imm, ST.Regidx rd))
    (RvcLui (@Sail.sign_extend' 6 20 imm)) rd.
Proof.
  intros Hq Hf Hrd Hnz rd imm. constructor.
  - prove_compressed Hq.
  - cbn [vm_rvc_body].
    rewrite c_lui_signed_value.
    apply vm_decode_c_lui; try assumption. now constructor.
  - intros s Hc. exact (sail_decode_c_lui_runs reject_effects s raw rd Hc Hq Hf eq_refl Hrd Hnz).
  - reflexivity.
Qed.

Theorem rvc_encoded_alu_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) ins (body : RvcIntegerBody) (rd : reg_id) r :
  rvc_alu_encoding half ins body rd ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W4 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_rvc_body h body rd (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros [Hcomp Hvm Hdec Hlower] Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf.
  exact (@rvc_alu_bare_quiescent_macro_full H cfg irqs mtime h s
    base size ram step_no exit_wait half ins body rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf Hcomp Hvm Hdec Hlower).
Qed.

Theorem rvc_encoded_alu_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) ins (body : RvcIntegerBody) (rd : reg_id) r :
  rvc_alu_encoding half ins body rd ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_rvc_body h body rd (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros [Hcomp Hvm Hdec Hlower] Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf.
  exact (@rvc_alu_bare_quiescent_macro_full_halfword H cfg irqs mtime h s
    base size ram step_no exit_wait half ins body rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf Hcomp Hvm Hdec Hlower).
Qed.
