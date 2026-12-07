(** * Clocked board dispatch of the enabled RV64F/D register moves *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull HartStateEquiv FenceEquiv LrScEquiv WfiBoundary
  ScalarAccessUpdateMip ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessFpMoveEncoding ScalarAccessFpMoveDecode
  ScalarAccessFpMoveState ScalarAccessBoardFpSignEncoded ScalarAccessBoardFpMoveFromX
  ScalarAccessBoardFpCompare ScalarAccessAtomicEncodingCoverage Bitfield.

Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Lemma scalar_sail_board_dispatch_fp_move
    sys h s step_no txns raw tlb ic fmt from_x rd rs1 :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  fp_enabled (hart_csr h) = true ->
  raw = encode_fp_move fmt from_x rd rs1 ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hfs -> Hreplay.
  pose proof (Hmisa 0%nat h (scalar_boundary_hart0 _ _ _ Hboundary)) as Hhart_misa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear (sail_mip_before_callback s)).
  { destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg
    (sail_mip_before_callback s)) Hzero_irq) as [Hcycle Hretire].
  pose proof (scalar_board_fetch_replay_base_run sys h txns
    (encode_fp_move fmt from_x rd rs1) tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  rewrite vm_decode_fp_move in Hfetch.
  assert (Hdecode : forall sampled fetched,
    R_hart h sampled ->
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    exists trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_fp_move fmt from_x rd rs1))
      fetched (scalar_fp_move_sail_instr fmt from_x rd rs1) fetched trace).
  { intros sampled fetched Hhart Hframe.
    pose proof (R_hart_frame_tlb h sampled fetched Hhart Hframe) as Hfetched.
    destruct (ScalarAccessBoardFpSignEncoded.scalar_fp_sign_encoded_misa h fetched Hfetched Hhart_misa)
      as (_ & HF & HD).
    exact (sail_decode_fp_move_agrees reject_effects h fetched fmt from_x rd rs1
      Hfetched Hfs HF (fun _ => HD)). }
  set (h_read := set_icache (set_tlb h tlb) ic).
  destruct from_x.
  - destruct (scalar_sail_board_fp_accrue_result_macro_from_fetch 0x80000000 sys h s step_no
      eval_fp_from_int_instr (encode_fp_move fmt true rd rs1)
      (I_FMvXToF fmt rd rs1) (scalar_fp_move_from_x_sail_instr fmt rd rs1)
      rd tlb ic txns Hboundary HS Hwait Hnone
      ltac:(intros sampled Hhart Hcache Hcontrols _;
        destruct (Hfetch sampled Hhart Hcache Hcontrols)
          as (Hsource & Hbus & fetched & tf & Hgenerated & Htlb & Hframe);
        destruct (Hdecode sampled fetched Hhart Hframe) as (td & Hdecoded);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, td; exact (conj Hgenerated (conj Htlb (conj Hframe Hdecoded))))
      ltac:(intros body Hbody;
        destruct (sail_scalar_fp_move_from_x_body_agrees reject_effects h_read body fmt rd rs1 Hbody)
          as (value & tr & Hresult & Hrun & Hwrite);
        exists fflag_NONE, value, tr; exact (conj Hresult (conj Hrun Hwrite)))
      ltac:(intros flags value Hsource Hresult;
        eapply StepUsing_FP_WriteFreg with (ins := I_FMvXToF fmt rd rs1);
        [exact Hwait | exact Hnone | exact Hsource | exact Hfs | reflexivity |];
        right; destruct fmt; exact Hresult)
      Htrace Hcycle Hretire)
      as (flags & value & final & trace & _ & _ & _ & _ & Hround & _ & Hcontrols & Hwaiting & Hreserved).
    eexists _, _, final. split.
    + exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
    + exact (conj Hwaiting (Hreserved Hreservation)).
  - destruct (scalar_sail_board_fp_accrue_xreg_macro_frames_from_fetch 0x80000000 sys h s step_no
      (encode_fp_move fmt false rd rs1) (I_FMvFToX fmt rd rs1)
      (scalar_fp_move_to_x_sail_instr fmt rd rs1) rd tlb ic txns Hboundary HS Hwait Hnone
      ltac:(intros sampled Hhart Hcache Hcontrols _;
        destruct (Hfetch sampled Hhart Hcache Hcontrols)
          as (Hsource & Hbus & fetched & tf & Hgenerated & Htlb & Hframe);
        destruct (Hdecode sampled fetched Hhart Hframe) as (td & Hdecoded);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, td; exact (conj Hgenerated (conj Htlb (conj Hframe Hdecoded))))
      ltac:(intros body Hbody;
        destruct (sail_scalar_fp_move_to_x_body_agrees reject_effects h_read body fmt rd rs1 Hbody)
          as (value & tr & Hresult & Hrun & Hwrite);
        exists fflag_NONE, value, tr; exact (conj Hresult (conj Hrun Hwrite)))
      (fun flags value Hsource Hresult =>
        scalar_fp_move_to_x_source_retires (board_to_platform_cfg board 0)
          (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
          (encode_fp_move fmt false rd rs1) fmt rd rs1 tlb ic txns
          flags value Hwait Hnone Hfs Hsource Hresult)
      Htrace Hcycle Hretire)
      as (flags & value & final & trace & _ & _ & _ & _ & Hround & _ & Hcontrols & Hwaiting & Hreserved).
    eexists _, _, final. split.
    + exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
    + exact (conj Hwaiting (Hreserved Hreservation)).
Qed.

Lemma scalar_raw_fp_move_word (raw : word32) fmt from_x :
  bv_extract 0 7 raw = Z_to_bv 7 0x53 ->
  bv_extract 20 12 raw = fp_move_imm12 fmt from_x ->
  bv_extract 12 3 raw = Z_to_bv 3 0 ->
  raw = encode_fp_move fmt from_x (bv_extract 7 5 raw) (bv_extract 15 5 raw).
Proof.
  intros Hop Himm Hfunct3. unfold encode_fp_move.
  rewrite <- Hop, <- Himm, <- Hfunct3.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 7%N 32%N raw) as H12.
  change (bv_concat 12 (bv_extract 7 5 raw) (bv_extract 0 7 raw) = bv_extract 0 12 raw) in H12.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 3%N 12%N 32%N raw) as H15.
  change (bv_concat 15 (bv_extract 12 3 raw) (bv_extract 0 12 raw) = bv_extract 0 15 raw) in H15.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 15%N 32%N raw) as H20.
  change (bv_concat 20 (bv_extract 15 5 raw) (bv_extract 0 15 raw) = bv_extract 0 20 raw) in H20.
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 12%N 20%N 32%N raw) as H32.
  change (bv_concat 32 (bv_extract 20 12 raw) (bv_extract 0 20 raw) = bv_extract 0 32 raw) in H32.
  rewrite H12, H15, H20, H32.
  symmetry. apply extract_all.
Qed.

Theorem scalar_sail_board_dispatch_raw_fp_move
    sys h s step_no txns raw tlb ic fmt from_x :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  fp_enabled (hart_csr h) = true ->
  bv_extract 0 7 raw = Z_to_bv 7 0x53 ->
  bv_extract 20 12 raw = fp_move_imm12 fmt from_x ->
  bv_extract 12 3 raw = Z_to_bv 3 0 ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hfs Hop Himm Hfunct3 Hfetch.
  exact (scalar_sail_board_dispatch_fp_move sys h s step_no txns raw tlb ic fmt from_x
    (bv_extract 7 5 raw) (bv_extract 15 5 raw)
    Hprofile Hwait Hnone Hfs (scalar_raw_fp_move_word raw fmt from_x Hop Himm Hfunct3) Hfetch).
Qed.
