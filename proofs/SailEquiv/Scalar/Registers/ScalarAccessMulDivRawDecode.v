(** * Classify raw RV64M instruction words by their opcode and funct fields *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield MulEquiv_Decode MulEquiv_DecodeFull
  MulEquiv_DivComposition MulEquiv_Macro MulEquiv_DivMacro ScalarAccessAtomicEncodingCoverage
  ScalarAccessBoardPagedMul ScalarAccessBoardPagedDiv ScalarAccessBoardDispatchMulDiv
  ScalarAccessBoardFetchReplay ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule
  LrScEquiv WfiBoundary.

Open Scope Z_scope.

Local Ltac join_word_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H; clear H.

Local Lemma scalar_m_word_fields raw :
  bv_concat 32 (bv_extract 25 7 raw)
    (bv_concat 25 (bv_extract 20 5 raw)
      (bv_concat 20 (bv_extract 15 5 raw)
        (bv_concat 15 (bv_extract 12 3 raw)
          (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw))))) = (raw : word32).
Proof.
  join_word_slice 5%N 7%N raw.
  join_word_slice 3%N 12%N raw.
  join_word_slice 5%N 15%N raw.
  join_word_slice 5%N 20%N raw.
  join_word_slice 7%N 25%N raw.
  apply extract_all.
Qed.

Local Ltac solve_m_fields raw Hop Hf7 Hf3 :=
  let C := fresh "Hfunct" in
  lazymatch type of Hf3 with
  | _ = ?selector => assert (C : bv_extract 12 3 raw = Z_to_bv 3 selector)
      by (apply bv_eq; rewrite Hf3; reflexivity)
  end;
  let Hw := fresh "Hword" in
  pose proof (scalar_m_word_fields raw) as Hw;
  rewrite Hop, Hf7, C in Hw;
  split; [symmetry; exact Hw|constructor].

Theorem scalar_rv64m_raw_encoding raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x33 ->
  bv_extract 25 7 raw = Z_to_bv 7 1 ->
  exists instruction rd,
    raw = encode_board_mul_div instruction rd /\ mul_div_decoded_ok instruction.
Proof.
  intros Hop Hf7.
  pose (f := bv_unsigned (bv_extract 12 3 raw)).
  pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hrange.
  change (0 <= f < 8) in Hrange.
  assert (Hcases : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7) by lia.
  destruct Hcases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]; unfold f in Hf.
  - exists (DecodedMultiply (DMul MdMUL (ST.Build_mul_op ST.Low ST.Signed ST.Signed)
      (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedMultiply (DMul MdMULH (ST.Build_mul_op ST.High ST.Signed ST.Signed)
      (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedMultiply (DMul MdMULHSU (ST.Build_mul_op ST.High ST.Signed ST.Unsigned)
      (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedMultiply (DMul MdMULHU (ST.Build_mul_op ST.High ST.Unsigned ST.Unsigned)
      (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DDiv false (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DDiv true (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DRem false (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DRem true (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
Qed.

Theorem scalar_rv64m_word_raw_encoding raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x3b ->
  bv_extract 25 7 raw = Z_to_bv 7 1 ->
  let f := bv_unsigned (bv_extract 12 3 raw) in
  f = 0 \/ 4 <= f ->
  exists instruction rd,
    raw = encode_board_mul_div instruction rd /\ mul_div_decoded_ok instruction.
Proof.
  intros Hop Hf7 f Hsupported.
  pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 raw)) as Hrange.
  change (0 <= f < 8) in Hrange.
  assert (Hcases : f = 0 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7) by lia.
  destruct Hcases as [Hf|[Hf|[Hf|[Hf|Hf]]]]; unfold f in Hf.
  - exists (DecodedMultiply (DMulW (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DDivW false (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DDivW true (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DRemW false (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
  - exists (DecodedDivide (DRemW true (bv_extract 15 5 raw) (bv_extract 20 5 raw))), (bv_extract 7 5 raw).
    solve_m_fields raw Hop Hf7 Hf.
Qed.

Theorem scalar_sail_board_dispatch_raw_rv64m `{FloatOps} sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let opcode := bv_extract 0 7 raw in
  let selector := bv_unsigned (bv_extract 12 3 raw) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 25 7 raw = Z_to_bv 7 1 ->
  (opcode = Z_to_bv 7 0x33 \/ (opcode = Z_to_bv 7 0x3b /\ (selector = 0 \/ 4 <= selector))) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board opcode selector Hprofile Hwait Hnone Hf7 Hop Hfetch.
  assert (Hencoded : exists instruction rd,
    raw = encode_board_mul_div instruction rd /\ mul_div_decoded_ok instruction).
  { destruct Hop as [Hbase|[Hword Hselector]].
    - exact (scalar_rv64m_raw_encoding raw Hbase Hf7).
    - exact (scalar_rv64m_word_raw_encoding raw Hword Hf7 Hselector). }
  destruct Hencoded as (instruction & rd & Hword & Hvalid).
  exact (scalar_sail_board_dispatch_mul_div sys h s step_no txns instruction rd raw tlb ic
    Hprofile Hwait Hnone Hvalid Hword Hfetch).
Qed.
