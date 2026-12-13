(** * Clocked board dispatch of register CSR instructions on mscratch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull LrScEquiv WfiBoundary Bitfield ScalarAccessAtomicEncodingCoverage
  CsrComposition CsrEquiv_PlainRw
  ScalarAccessMscratchDecode ScalarAccessMscratchSourceStep ScalarAccessMscratchModify
  ScalarAccessUpdateMip ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardMscratch ScalarAccessBoardMscratchModify ScalarAccessBoardFetchReplay.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_mscratch `{FloatOps} sys h s step_no txns raw tlb ic op rs1 rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  hart_priv h = PrivM ->
  raw = encode_csr_reg plain_mscratch_addr rs1 rd op ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hmachine -> Hreplay.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear (sail_mip_before_callback s)).
  { destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg
    (sail_mip_before_callback s)) Hzero_irq) as [Hcycle Hretire].
  pose proof (scalar_board_fetch_replay_base_run sys h txns
    (encode_csr_reg plain_mscratch_addr rs1 rd op) tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  destruct (decode_mscratch_csr_reg_agrees_any rs1 rd op) as [Hsource_decode Hsail_decode].
  change (decode32 (encode_csr_reg plain_mscratch_addr rs1 rd op) =
    Some (I_CSRReg (vm_csrop op) rd rs1 plain_mscratch_addr)) in Hsource_decode.
  change (Sail.ext_decode (encode_csr_reg plain_mscratch_addr rs1 rd op) =
    ST.returnM (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, op))) in Hsail_decode.
  rewrite Hsource_decode in Hfetch.
  destruct op.
  - destruct (scalar_mscratch_write_available (hart_csr h) (read_xreg h rs1)) as [cs' Hwrite].
    destruct (scalar_sail_board_csrrw_mscratch_macro_from_fetch 0x80000000 sys h s step_no
      rs1 rd tlb ic txns cs' Hboundary HS Hwait Hnone Hmachine Hwrite Hfetch Htrace Hcycle Hretire)
      as (final & trace & _ & _ & _ & Hround & _ & _ & _ & _ & Hcontrol & Hwaiting & Hreserved).
    eexists _, _, final. split.
    + exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrol).
    + exact (conj Hwaiting (Hreserved Hreservation)).
  - destruct (scalar_mscratch_modify_csr_available h rs1 false) as [cs' Hwrite].
    destruct (scalar_sail_board_mscratch_modify_macro_from_fetch 0x80000000 sys h s step_no
      rs1 rd false tlb ic txns cs' Hboundary HS Hwait Hnone Hmachine Hwrite
      ltac:(intros sampled Hhart Hcache Hcontrols;
        destruct (Hfetch sampled Hhart Hcache Hcontrols)
          as (Hsource & Hbus & fetched & tf & Hrun & Htlb & Hframe);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, nil; split; [exact Hrun|]; split; [exact Htlb|]; split; [exact Hframe|];
        change (sail_run (with_registers reject_effects)
          (Sail.ext_decode (encode_csr_reg plain_mscratch_addr rs1 rd ST.CSRRS))
          fetched (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, ST.CSRRS)) fetched nil);
        rewrite Hsail_decode; constructor)
      Htrace Hcycle Hretire)
      as (final & trace & _ & _ & _ & Hround & _ & _ & _ & _ & Hcontrol & Hwaiting & Hreserved).
    eexists _, _, final. split.
    + exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrol).
    + exact (conj Hwaiting (Hreserved Hreservation)).
  - destruct (scalar_mscratch_modify_csr_available h rs1 true) as [cs' Hwrite].
    destruct (scalar_sail_board_mscratch_modify_macro_from_fetch 0x80000000 sys h s step_no
      rs1 rd true tlb ic txns cs' Hboundary HS Hwait Hnone Hmachine Hwrite
      ltac:(intros sampled Hhart Hcache Hcontrols;
        destruct (Hfetch sampled Hhart Hcache Hcontrols)
          as (Hsource & Hbus & fetched & tf & Hrun & Htlb & Hframe);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, nil; split; [exact Hrun|]; split; [exact Htlb|]; split; [exact Hframe|];
        change (sail_run (with_registers reject_effects)
          (Sail.ext_decode (encode_csr_reg plain_mscratch_addr rs1 rd ST.CSRRC))
          fetched (ST.CSRReg (plain_mscratch_addr, ST.Regidx rs1, ST.Regidx rd, ST.CSRRC)) fetched nil);
        rewrite Hsail_decode; constructor)
      Htrace Hcycle Hretire)
      as (final & trace & _ & _ & _ & Hround & _ & _ & _ & _ & Hcontrol & Hwaiting & Hreserved).
    eexists _, _, final. split.
    + exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrol).
    + exact (conj Hwaiting (Hreserved Hreservation)).
Qed.

Lemma scalar_raw_mscratch_word raw op :
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  bv_extract 20 12 raw = plain_mscratch_addr ->
  bv_extract 12 3 raw = csr_funct3 false op ->
  raw = encode_csr_reg plain_mscratch_addr (bv_extract 15 5 raw) (bv_extract 7 5 raw) op.
Proof.
  intros Hop Hcsr Hkind. unfold encode_csr_reg, encode_csr_raw.
  rewrite <- Hop, <- Hcsr, <- Hkind. symmetry.
  let join upper lower :=
    let Hjoin := fresh "Hjoin" in
    let width := eval compute in (upper + lower)%N in
    pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix upper lower 32%N raw) as Hjoin;
    change (bv_concat width (bv_extract lower upper raw) (bv_extract 0 lower raw) =
      bv_extract 0 width raw) in Hjoin;
    rewrite Hjoin; clear Hjoin
  in
  join 5%N 7%N; join 3%N 12%N; join 5%N 15%N; join 12%N 20%N.
  apply extract_all.
Qed.

Theorem scalar_sail_board_dispatch_raw_mscratch `{FloatOps} sys h s step_no txns raw tlb ic op :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  hart_priv h = PrivM ->
  bv_extract 0 7 raw = Z_to_bv 7 0x73 ->
  bv_extract 20 12 raw = plain_mscratch_addr ->
  bv_extract 12 3 raw = csr_funct3 false op ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hmachine Hop Hcsr Hkind Hfetch.
  exact (scalar_sail_board_dispatch_mscratch sys h s step_no txns raw tlb ic op
    (bv_extract 15 5 raw) (bv_extract 7 5 raw) Hprofile Hwait Hnone Hmachine
    (scalar_raw_mscratch_word raw op Hop Hcsr Hkind) Hfetch).
Qed.
