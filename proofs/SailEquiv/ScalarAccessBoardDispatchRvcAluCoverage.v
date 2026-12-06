(** * Field-certified compressed ALU writeback coverage *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary RvcDecode RvcEquiv_MoreOps DecodedBaseALU RvcAddiComposition RvcEquiv_AluMacro
  Bitfield
  ScalarAccessBoardDispatchRvcWrite ScalarAccessBoardDispatchCoverage
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile ClockBridge.

Open Scope Z_scope.

(** A raw halfword is covered when one of the checked Sail/VM field
    certificates identifies its exact instruction body and destination. *)
Definition scalar_rvc_alu_field_coverage (half : word16) : Prop :=
  exists ins body rd, rvc_alu_encoding half ins body rd.

Definition scalar_board_compressed_alu_fetch_coverage `{FloatOps} : Prop :=
  forall step_no sys h s txns half tlb ic,
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs (sail_rva20s64_board_config 0x80000000) sys 0)
      (clint_mtime (sys_clint sys)) = None ->
    scalar_rvc_alu_field_coverage half ->
    scalar_board_fetch_replay sys h txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution
        (sail_rva20s64_board_config 0x80000000) step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.

Theorem scalar_board_compressed_alu_fetch_coverage_from_certificate_dispatch `{FloatOps} :
  scalar_board_compressed_alu_fetch_coverage.
Proof.
  intros step_no sys h s txns half tlb ic Hprofile Hwait Hnone
    (ins & body & rd & Hcertificate) Hreplay.
  exact (scalar_sail_board_dispatch_rvc_write sys h s step_no txns half tlb ic
    ins body rd Hprofile Hwait Hnone Hcertificate Hreplay).
Qed.

(** Each certificate below records the exact field restrictions needed by a
    supported compressed integer class. The generic dispatch reduction above
    consumes only the resulting packaged certificate. *)
Lemma scalar_rvc_slli_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 2)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_SLLI (rvc_imm6 raw, ST.Regidx (bv_extract 7 5 raw))),
    (RvcBaseALU (BaseShift ST.SLLI (rvc_imm6 raw) (bv_extract 7 5 raw))),
    (bv_extract 7 5 raw).
  exact (rvc_c_slli_encoding raw Hq Hf).
Qed.

Lemma scalar_rvc_srli_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Hsub : bv_extract 10 2 raw = Z_to_bv 2 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_SRLI (rvc_imm6 raw, ST.Cregidx (bv_extract 7 3 raw))),
    (RvcBaseALU (BaseShift ST.SRLI (rvc_imm6 raw) (rvc_reg (bv_extract 7 3 raw)))),
    (rvc_reg (bv_extract 7 3 raw)).
  exact (rvc_c_srli_encoding raw Hq Hf Hsub).
Qed.

Lemma scalar_rvc_srai_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Hsub : bv_extract 10 2 raw = Z_to_bv 2 1) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_SRAI (rvc_imm6 raw, ST.Cregidx (bv_extract 7 3 raw))),
    (RvcBaseALU (BaseShift ST.SRAI (rvc_imm6 raw) (rvc_reg (bv_extract 7 3 raw)))),
    (rvc_reg (bv_extract 7 3 raw)).
  exact (rvc_c_srai_encoding raw Hq Hf Hsub).
Qed.

Lemma scalar_rvc_andi_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Hsub : bv_extract 10 2 raw = Z_to_bv 2 2) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_ANDI (rvc_imm6 raw, ST.Cregidx (bv_extract 7 3 raw))),
    (RvcBaseALU (BaseImm ST.ANDI (@Sail.sign_extend' 6 12 (rvc_imm6 raw))
      (rvc_reg (bv_extract 7 3 raw)))), (rvc_reg (bv_extract 7 3 raw)).
  exact (rvc_c_andi_encoding raw Hq Hf Hsub).
Qed.

Lemma scalar_rvc_mv_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 2)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Htop : bv_extract 12 4 raw = Z_to_bv 4 8)
    (Hrs : bv_unsigned (bv_extract 2 5 raw) <> 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_MV (ST.Regidx (bv_extract 7 5 raw), ST.Regidx (bv_extract 2 5 raw))),
    (RvcBaseALU (BaseReg ST.ADD rvc_x0 (bv_extract 2 5 raw))), (bv_extract 7 5 raw).
  exact (rvc_c_mv_encoding raw Hq Hf Htop Hrs).
Qed.

Lemma scalar_rvc_add_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 2)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Htop : bv_extract 12 4 raw = Z_to_bv 4 9)
    (Hrs : bv_unsigned (bv_extract 2 5 raw) <> 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_ADD (ST.Regidx (bv_extract 7 5 raw), ST.Regidx (bv_extract 2 5 raw))),
    (RvcBaseALU (BaseReg ST.ADD (bv_extract 7 5 raw) (bv_extract 2 5 raw))),
    (bv_extract 7 5 raw).
  exact (rvc_c_add_encoding raw Hq Hf Htop Hrs).
Qed.

Lemma scalar_rvc_li_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 2) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_LI (rvc_imm6 raw, ST.Regidx (bv_extract 7 5 raw))),
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 (rvc_imm6 raw)) rvc_x0)),
    (bv_extract 7 5 raw).
  exact (rvc_c_li_encoding raw Hq Hf).
Qed.

Lemma scalar_rvc_addi4spn_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 0)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 0)
    (Hnz : rvc_addi4spn_imm8 raw <> Z_to_bv 8 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_ADDI4SPN (ST.Cregidx (bv_extract 2 3 raw), rvc_addi4spn_imm8 raw)),
    (RvcBaseALU (BaseImm ST.ADDI (bv_zero_extend 12 (rvc_addi4spn_offset raw)) rvc_x2)),
    (rvc_reg (bv_extract 2 3 raw)).
  exact (rvc_c_addi4spn_encoding raw Hq Hf Hnz).
Qed.

Lemma scalar_rvc_addi16sp_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 3)
    (Hrd : bv_extract 7 5 raw = rvc_x2)
    (Hnz : bv_unsigned (rvc_addi16sp_imm6 raw) <> 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_ADDI16SP (rvc_addi16sp_imm6 raw)),
    (RvcBaseALU (BaseImm ST.ADDI (bv_sign_extend 12
      (bv_concat 10 (rvc_addi16sp_imm6 raw) (Z_to_bv 4 0))) rvc_x2)), rvc_x2.
  exact (rvc_c_addi16sp_encoding raw Hq Hf Hrd Hnz).
Qed.

Lemma scalar_rvc_reg_alu_field_certificate (raw : word16) (subop : Z)
    (Hcase : subop = 0 \/ subop = 1 \/ subop = 2 \/ subop = 3)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 4)
    (Hsub : bv_extract 10 2 raw = Z_to_bv 2 3)
    (Htop : bv_extract 10 6 raw = Z_to_bv 6 35)
    (Hfun : bv_extract 5 2 raw = Z_to_bv 2 subop) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  let r1 := constr:(bv_extract 7 3 raw) in
  let r2 := constr:(bv_extract 2 3 raw) in
  let ins := constr:(match subop with
    | 0 => ST.C_SUB (ST.Cregidx r1, ST.Cregidx r2)
    | 1 => ST.C_XOR (ST.Cregidx r1, ST.Cregidx r2)
    | 2 => ST.C_OR (ST.Cregidx r1, ST.Cregidx r2)
    | _ => ST.C_AND (ST.Cregidx r1, ST.Cregidx r2)
  end) in
  let op := constr:(match subop with
    0 => ST.SUB | 1 => ST.XOR | 2 => ST.OR | _ => ST.AND end) in
  exists ins, (RvcBaseALU (BaseReg op (rvc_reg r1) (rvc_reg r2))), (rvc_reg r1).
  exact (rvc_c_reg_alu_encoding raw subop Hcase Hq Hf Hsub Htop Hfun).
Qed.

Lemma scalar_rvc_lui_field_certificate (raw : word16)
    (Hq : bv_extract 0 2 raw = Z_to_bv 2 1)
    (Hf : bv_extract 13 3 raw = Z_to_bv 3 3)
    (Hrd : bv_unsigned (bv_extract 7 5 raw) <> 2)
    (Hnz : bv_unsigned (rvc_imm6 raw) <> 0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_LUI (rvc_imm6 raw, ST.Regidx (bv_extract 7 5 raw))),
    (RvcLui (@Sail.sign_extend' 6 20 (rvc_imm6 raw))), (bv_extract 7 5 raw).
  exact (rvc_c_lui_encoding raw Hq Hf Hrd Hnz).
Qed.

Lemma scalar_rvc_c_addi_field_certificate (raw : word16) (imm : bv 6) (rd : reg_id)
    (Hfields : rvc_ci_fields raw imm rd)
    (Hrd : ST.Regidx rd <> ST.Regidx rvc_x0) :
  scalar_rvc_alu_field_coverage raw.
Proof.
  exists (ST.C_ADDI (imm, ST.Regidx rd)),
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)), rd.
  exact (scalar_rvc_c_addi_encoding raw imm rd Hfields Hrd).
Qed.
