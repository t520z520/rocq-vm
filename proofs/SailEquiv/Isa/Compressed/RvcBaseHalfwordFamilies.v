From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield RamChunks BareFetch FetchWordAgreement SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge
  RamReadAdapter JumpAlignment DecodedBaseALU RvcDecode RvcFetch RvcComposition
  RvcFullComposition RvcFetchPhysical2 RvcFetchBaseHalfwordPC
  RvcHalfwordComposition RvcBaseHalfwordComposition ActiveOpImm
  OpImmComposition DecodeEquiv_OpImm DecodeEquiv_Op DecodeEquiv_OpW
  DecodeEquiv_ShiftImm RegALUComposition RegALUWComposition ShiftImmComposition
  XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer
  SailIrqUpdate HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* One classifier/encoding for every already-checked base-ALU family.  *)
(* ------------------------------------------------------------------ *)

Definition encode_base_alu (c : BaseALU) (rd : reg_id) : word32 :=
  match c with
  | BaseImm op imm rs => encode_opimm op imm rs rd
  | BaseReg op rs1 rs2 => encode_op op rs1 rs2 rd
  | BaseRegW op rs1 rs2 => encode_opw op rs1 rs2 rd
  | BaseShift op shamt rs => encode_shiftimm op shamt rs rd
  | BaseShiftW op shamt rs => encode_shiftimm32 op shamt rs rd
  | BaseAddIW imm rs => encode_addiw imm rs rd
  end.

Lemma encode_base_alu_decode c rd :
  decode32 (encode_base_alu c rd) = Some (vm_base_alu c rd) /\
  Sail.ext_decode (encode_base_alu c rd) = ST.returnM (sail_base_alu c rd).
Proof.
  destruct c; cbn [encode_base_alu vm_base_alu sail_base_alu]; split.
  - apply vm_decode_opimm.
  - apply sail_decode_opimm.
  - apply vm_decode_op.
  - apply sail_decode_op.
  - apply vm_decode_opw.
  - apply sail_decode_opw.
  - apply vm_decode_shiftimm.
  - apply sail_decode_shiftimm.
  - apply vm_decode_shiftimm32.
  - apply sail_decode_shiftimm32.
  - apply vm_decode_addiw.
  - apply sail_decode_addiw.
Qed.

Lemma encode_base_alu_low_two c rd :
  bv_extract 0 2 (encode_base_alu c rd) = Z_to_bv 2 3.
Proof.
  destruct c; cbn [encode_base_alu].
  - apply encode_opimm_low_two.
  - apply encode_op_low_two.
  - apply encode_opw_low_two.
  - apply encode_shiftimm_low_two.
  - apply encode_shiftimm32_low_two.
  - apply encode_addiw_low_two.
Qed.

Lemma ram_base_alu_not_compressed ram pc c rd :
  ram_word32 ram pc = encode_base_alu c rd ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro Hword. apply ram_word32_not_compressed.
  rewrite Hword. apply encode_base_alu_low_two.
Qed.

(* The classifier is inhabited by concrete, distinct family members. *)
Example base_alu_family_witness_reg :
  decode32 (encode_base_alu
    (BaseReg ST.ADD (Z_to_bv 5 1) (Z_to_bv 5 2)) (Z_to_bv 5 3)) =
    Some (vm_base_alu
      (BaseReg ST.ADD (Z_to_bv 5 1) (Z_to_bv 5 2)) (Z_to_bv 5 3)) /\
  Sail.ext_decode (encode_base_alu
    (BaseReg ST.ADD (Z_to_bv 5 1) (Z_to_bv 5 2)) (Z_to_bv 5 3)) =
    ST.returnM (sail_base_alu
      (BaseReg ST.ADD (Z_to_bv 5 1) (Z_to_bv 5 2)) (Z_to_bv 5 3)).
Proof. apply encode_base_alu_decode. Qed.

Example base_alu_family_witness_addiw :
  decode32 (encode_base_alu
    (BaseAddIW (Z_to_bv 12 7) (Z_to_bv 5 4)) (Z_to_bv 5 5)) =
    Some (vm_base_alu
      (BaseAddIW (Z_to_bv 12 7) (Z_to_bv 5 4)) (Z_to_bv 5 5)) /\
  Sail.ext_decode (encode_base_alu
    (BaseAddIW (Z_to_bv 12 7) (Z_to_bv 5 4)) (Z_to_bv 5 5)) =
    ST.returnM (sail_base_alu
      (BaseAddIW (Z_to_bv 12 7) (Z_to_bv 5 4)) (Z_to_bv 5 5)).
Proof. apply encode_base_alu_decode. Qed.

(* ------------------------------------------------------------------ *)
(* One umbrella corollary for every encoded base-ALU family.           *)
(* ------------------------------------------------------------------ *)

Corollary base_alu_bare_quiescent_macro_halfword_encoded `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait c rd r rhi :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_base_alu c rd ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) (bv_add_Z pc 2) ->
  sail_bare_halfword_fetch_profile base size s pc r rhi ->
  exists ic s' tr,
    let h' := retire_base_alu h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm pc Hword Hbare Hp0 Hp1 Hprofile.
  assert (Hnc : is_compressed (ram_half ram pc) = false)
    by (apply (ram_base_alu_not_compressed ram pc c rd Hword)).
  assert (Hvm : decode32 (ram_word32 ram pc) = Some (vm_base_alu c rd)).
  { rewrite Hword. exact (proj1 (encode_base_alu_decode c rd)). }
  assert (Hsail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (sail_base_alu c rd)).
  { rewrite Hword. exact (proj2 (encode_base_alu_decode c rd)). }
  apply (base_alu_bare_quiescent_macro_halfword cfg irqs mtime h s
    base size ram step_no exit_wait c rd r rhi
    Hinit Hirq Hempty Hwait Hint Hcm Hnc Hvm Hsail Hbare Hp0 Hp1 Hprofile).
Qed.
