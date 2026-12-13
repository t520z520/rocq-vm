(** * Clocked retirement of decoded base register instructions *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardDispatchBaseAlu
  ScalarAccessBaseRegisterDecodeComplete RvcBaseHalfwordFamilies.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_base_register `{FloatOps}
    sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let opcode := bv_extract 0 7 raw in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  (opcode = Z_to_bv 7 0x33 /\ exists op rd rs1 rs2,
      decode32 raw = Some (I_Op op rd rs1 rs2)) \/
  (opcode = Z_to_bv 7 0x3b /\ exists op rd rs1 rs2,
      decode32 raw = Some (I_Op32 op rd rs1 rs2)) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board opcode Hprofile Hwait Hnone Hdecode Hfetch.
  assert (Hencoded : exists c rd, raw = encode_base_alu c rd).
  { destruct Hdecode as [[Hop (op & rd & rs1 & rs2 & Hvm)] | [Hop (op & rd & rs1 & rs2 & Hvm)]].
    - destruct (scalar_base_alu_raw_op_complete raw op rd rs1 rs2 Hop Hvm) as (c & Hraw & _).
      now exists c, rd.
    - destruct (scalar_base_alu_raw_op32_complete raw op rd rs1 rs2 Hop Hvm) as (c & Hraw & _).
      now exists c, rd. }
  destruct Hencoded as (c & rd & Hraw).
  exact (scalar_sail_board_dispatch_base_alu sys h s step_no txns c rd raw tlb ic
    Hprofile Hwait Hnone Hraw Hfetch).
Qed.
