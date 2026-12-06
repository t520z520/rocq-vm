(** * LUI dispatch from raw matched fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge LrScEquiv
  WfiBoundary Bitfield IrqEquivTimerProfile DecodeEquiv_Upper ExecEquiv_Upper
  ScalarAccessAtomicEncodingCoverage ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile ScalarAccessBoardClockedIntWrite.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_lui_raw_encoding (raw : word32) :
  bv_extract 0 7 raw = Z_to_bv 7 0x37 ->
  encode_upper ST.LUI (bv_extract 12 20 raw) (bv_extract 7 5 raw) = raw.
Proof.
  intro Hop. unfold encode_upper.
  change (Z_to_bv 7 0x37) with (uop_opcode ST.LUI) in Hop.
  rewrite <- Hop.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 7%N 32%N raw) as Hlo.
  change (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw) = bv_extract 0 12 raw) in Hlo.
  rewrite Hlo.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 20%N 12%N 32%N raw) as Hword.
  change (bv_concat 32 (bv_extract 12 20 raw) (bv_extract 0 12 raw) = bv_extract 0 32 raw) in Hword.
  rewrite Hword. apply extract_all.
Qed.

Theorem scalar_sail_board_dispatch_raw_lui `{FloatOps} sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x37 ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime Hprofile Hwait Hnone Hop Hreplay.
  set (imm := bv_extract 12 20 raw).
  set (rd := bv_extract 7 5 raw).
  pose proof (scalar_lui_raw_encoding raw Hop) as Hraw.
  change (encode_upper ST.LUI imm rd = raw) in Hraw.
  pose proof (vm_decode_upper ST.LUI imm rd) as Hsource.
  rewrite Hraw in Hsource.
  change (decode32 raw = Some (I_LUI rd (upper_imm imm))) in Hsource.
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  assert (Hsail : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (ST.UTYPE (imm, ST.Regidx rd, ST.LUI)) fetched trace).
  { intros fetched _. rewrite <- Hraw, sail_decode_upper. exists []. constructor. }
  destruct (scalar_sail_board_clocked_base_write_from_fetch 0x80000000 sys h s step_no
    raw (I_LUI rd (upper_imm imm)) (ST.UTYPE (imm, ST.Regidx rd, ST.LUI)) rd (upper_imm imm)
    tlb ic txns Hprofile Hwait Hnone Hsource Hfetch Hsail
    ltac:(intros body _;
      change (exists trace, sail_run (with_registers reject_effects)
        (Sail.execute_UTYPE imm (ST.Regidx rd) ST.LUI) body Sail.RETIRE_SUCCESS
        (sail_xwrite body rd (upper_imm imm)) trace);
      destruct (sail_wX_bits_runs reject_effects body rd (upper_imm imm)) as [tw Hw];
      exists (tw ++ []); unfold Sail.execute_UTYPE;
      eapply (sail_run_bind _ (Sail.wX_bits (ST.Regidx rd) (upper_imm imm)));
      [exact Hw|constructor])
    (fun Hf => @StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h txns 4 raw tlb ic rd
      (upper_imm imm) false Hwait Hnone Hf) (proj1 Hreplay))
    as (final & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, final. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
