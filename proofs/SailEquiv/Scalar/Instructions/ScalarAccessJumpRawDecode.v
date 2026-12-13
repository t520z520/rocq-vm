(** * Canonical field reconstruction for raw JAL and JALR *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge Bitfield DecodeEquiv_Jump LrScEquiv
  WfiBoundary ScalarAccessAtomicEncodingCoverage ScalarAccessBoardDispatchJump
  ScalarAccessBoardFetchReplay ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile.

Open Scope Z_scope.

Local Ltac join_jump_slice n m w :=
  let H := fresh "Hjoin" in
  let width := eval compute in (n + m)%N in
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix n m 32%N w) as H;
  change (bv_concat width (bv_extract m n w) (bv_extract 0 m w) =
    bv_extract 0 width w) in H;
  rewrite H; clear H.

Definition scalar_raw_jal_immediate (raw : word32) : bv 20 :=
  bv_concat 20 (bv_extract 31 1 raw)
    (bv_concat 19 (bv_extract 12 8 raw)
      (bv_concat 11 (bv_extract 20 1 raw) (bv_extract 21 10 raw))).

Lemma scalar_jal_raw_encode raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x6f ->
  encode_jal (scalar_raw_jal_immediate raw) (bv_extract 7 5 raw) = raw.
Proof.
  intro Hop. unfold encode_jal, scalar_raw_jal_immediate. rewrite <- Hop.
  rewrite (extract_concat_high 1%N 19%N 1%N).
  rewrite (extract_concat_low 1%N 19%N 0%N 10%N) by lia.
  rewrite (extract_concat_low 8%N 11%N 0%N 10%N) by lia.
  rewrite (extract_concat_low 1%N 10%N 0%N 10%N) by lia.
  rewrite (extract_concat_low 1%N 19%N 10%N 1%N) by lia.
  rewrite (extract_concat_low 8%N 11%N 10%N 1%N) by lia.
  rewrite (extract_concat_high 1%N 10%N 1%N).
  rewrite (extract_concat_low 1%N 19%N 11%N 8%N) by lia.
  rewrite (extract_concat_high 8%N 11%N 8%N).
  rewrite !extract_all.
  join_jump_slice 5%N 7%N raw.
  join_jump_slice 8%N 12%N raw.
  join_jump_slice 1%N 20%N raw.
  join_jump_slice 10%N 21%N raw.
  join_jump_slice 1%N 31%N raw.
  apply extract_all.
Qed.

Lemma scalar_jalr_raw_encode raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x67 ->
  bv_extract 12 3 raw = Z_to_bv 3 0 ->
  encode_jalr (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) = raw.
Proof.
  intros Hop Hfunct. unfold encode_jalr. rewrite <- Hop, <- Hfunct.
  join_jump_slice 5%N 7%N raw.
  join_jump_slice 3%N 12%N raw.
  join_jump_slice 5%N 15%N raw.
  join_jump_slice 12%N 20%N raw.
  apply extract_all.
Qed.

Theorem scalar_sail_board_dispatch_raw_jump `{FloatOps} sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  (bv_extract 0 7 raw = Z_to_bv 7 0x6f \/
   (bv_extract 0 7 raw = Z_to_bv 7 0x67 /\ bv_extract 12 3 raw = Z_to_bv 3 0)) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone [Hop|[Hop Hfunct]] Hfetch.
  - exact (scalar_sail_board_dispatch_jal sys h s step_no txns raw tlb ic
      (scalar_raw_jal_immediate raw) (bv_extract 7 5 raw) Hprofile Hwait Hnone
      (eq_sym (scalar_jal_raw_encode raw Hop)) Hfetch).
  - exact (scalar_sail_board_dispatch_jalr sys h s step_no txns raw tlb ic
      (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) Hprofile Hwait Hnone
      (eq_sym (scalar_jalr_raw_encode raw Hop Hfunct)) Hfetch).
Qed.
