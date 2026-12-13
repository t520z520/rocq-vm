(** * Reduce base dispatch by discharging the integer arithmetic and branch cases *)
From Stdlib Require Import ZArith Relations.Relation_Operators Classical_Prop.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchImmediate
  ScalarAccessBoardDispatchRegister ScalarAccessBoardDispatchBranch ScalarAccessMulDivRawDecode
  ScalarAccessJumpRawDecode ScalarAccessBoardDispatchLui ScalarAccessBoardDispatchUpper.

Open Scope Z_scope.

Inductive scalar_base_integer_encoding (raw : word32) : Prop :=
| ScalarBaseIntegerImmediate :
    (bv_extract 0 7 raw = Z_to_bv 7 0x13 /\ exists op rd rs imm,
       decode32 raw = Some (I_OpImm op rd rs imm)) \/
    (bv_extract 0 7 raw = Z_to_bv 7 0x1b /\ exists op rd rs imm,
       decode32 raw = Some (I_OpImm32 op rd rs imm)) ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerRegister :
    (bv_extract 0 7 raw = Z_to_bv 7 0x33 /\ exists op rd rs1 rs2,
       decode32 raw = Some (I_Op op rd rs1 rs2)) \/
    (bv_extract 0 7 raw = Z_to_bv 7 0x3b /\ exists op rd rs1 rs2,
       decode32 raw = Some (I_Op32 op rd rs1 rs2)) ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerMulDiv :
    bv_extract 25 7 raw = Z_to_bv 7 1 ->
    (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/
     (bv_extract 0 7 raw = Z_to_bv 7 0x3b /\
       (bv_unsigned (bv_extract 12 3 raw) = 0 \/ 4 <= bv_unsigned (bv_extract 12 3 raw)))) ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerBranch op rs1 rs2 imm :
    bv_extract 0 7 raw = Z_to_bv 7 0x63 ->
    decode32 raw = Some (I_Branch op rs1 rs2 imm) ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerJump :
    (bv_extract 0 7 raw = Z_to_bv 7 0x6f \/
      (bv_extract 0 7 raw = Z_to_bv 7 0x67 /\ bv_extract 12 3 raw = Z_to_bv 3 0)) ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerLui :
    bv_extract 0 7 raw = Z_to_bv 7 0x37 ->
    scalar_base_integer_encoding raw
| ScalarBaseIntegerAuipc :
    bv_extract 0 7 raw = Z_to_bv 7 0x17 ->
    scalar_base_integer_encoding raw.

Theorem scalar_sail_board_dispatch_base_integer `{FloatOps}
    sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  scalar_base_integer_encoding raw ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hencoding Hfetch.
  destruct Hencoding as [Himm | Hreg | Hf7 Hop | op rs1 rs2 imm Hop Hdecode | Hjump | Hlui | Hauipc].
  - exact (scalar_sail_board_dispatch_base_immediate sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Himm Hfetch).
  - exact (scalar_sail_board_dispatch_base_register sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hreg Hfetch).
  - exact (scalar_sail_board_dispatch_raw_rv64m sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hf7 Hop Hfetch).
  - exact (scalar_sail_board_dispatch_raw_branch sys h s step_no txns op rs1 rs2 imm raw tlb ic
      Hprofile Hwait Hnone Hop Hdecode Hfetch).
  - exact (scalar_sail_board_dispatch_raw_jump sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hjump Hfetch).
  - exact (scalar_sail_board_dispatch_raw_lui sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hlui Hfetch).
  - exact (scalar_sail_board_dispatch_raw_upper sys h s step_no txns raw tlb ic ST.AUIPC
      Hprofile Hwait Hnone Hauipc Hfetch).
Qed.

Theorem scalar_base_fetch_coverage_after_integer `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  (forall step_no sys h s txns raw tlb ic,
    clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
      reset sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None ->
    ~ scalar_base_integer_encoding raw ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_base_fetch_coverage initial_ram disk sectors.
Proof.
  intros board reset Hremaining step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hfetch.
  destruct (Classical_Prop.classic (scalar_base_integer_encoding raw)) as [Hint|Hother].
  - exact (scalar_sail_board_dispatch_base_integer sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hint Hfetch).
  - exact (Hremaining step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hother Hfetch).
Qed.
