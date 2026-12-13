(** * Clocked board dispatch of the enabled FMIN/FMAX encodings *)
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
  ScalarAccessBoardFetchReplay ScalarAccessFpMinMaxEncoding ScalarAccessFpMinMaxDecode
  ScalarAccessFpMinMaxState ScalarAccessBoardFpSignEncoded ScalarAccessBoardFpMinMax
  ScalarAccessBaseRegisterDecodeComplete.

Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Theorem scalar_sail_board_dispatch_fp_minmax
    sys h s step_no txns raw tlb ic fmt op rd rs1 rs2 :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  fp_enabled (hart_csr h) = true ->
  raw = encode_fp_minmax fmt op rd rs1 rs2 ->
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
    (encode_fp_minmax fmt op rd rs1 rs2) tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  rewrite vm_decode_fp_minmax in Hfetch.
  destruct (scalar_sail_board_fp_minmax_macro_from_fetch 0x80000000 sys h s step_no
    (encode_fp_minmax fmt op rd rs1 rs2) fmt op rd rs1 rs2 tlb ic txns Hboundary HS Hwait Hnone Hfs
    ltac:(intros sampled Hhart Hcache Hcontrols _;
      destruct (Hfetch sampled Hhart Hcache Hcontrols)
        as (Hsource & Hbus & fetched & tf & Hgenerated & Htlb & Hframe);
      pose proof (R_hart_frame_tlb h sampled fetched Hhart Hframe) as Hfetched;
      destruct (ScalarAccessBoardFpSignEncoded.scalar_fp_sign_encoded_misa h fetched Hfetched Hhart_misa)
        as (_ & HF & HD);
      destruct (sail_decode_fp_minmax_agrees reject_effects h fetched fmt op rd rs1 rs2
        Hfetched Hfs HF (fun _ => HD)) as (td & Hdecode);
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf, td; exact (conj Hgenerated (conj Htlb (conj Hframe Hdecode))))
    Htrace Hcycle Hretire)
    as (flags & value & final & trace & _ & _ & _ & _ & Hround & _ & Hcontrols & Hwaiting & Hreserved).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
  - exact (conj Hwaiting (Hreserved Hreservation)).
Qed.

Lemma scalar_raw_fp_minmax_word raw fmt op :
  bv_extract 0 7 raw = Z_to_bv 7 0x53 ->
  bv_extract 25 7 raw = fp_minmax_funct7 fmt ->
  bv_extract 12 3 raw = fp_minmax_funct3 op ->
  raw = encode_fp_minmax fmt op (bv_extract 7 5 raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw).
Proof.
  intros Hop Hwidth Hopkind. unfold encode_fp_minmax.
  rewrite <- Hop, <- Hwidth, <- Hopkind.
  symmetry. apply ScalarAccessBaseRegisterDecodeComplete.scalar_base_reg_word_fields.
Qed.

Theorem scalar_sail_board_dispatch_raw_fp_minmax
    sys h s step_no txns raw tlb ic fmt op :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  fp_enabled (hart_csr h) = true ->
  bv_extract 0 7 raw = Z_to_bv 7 0x53 ->
  bv_extract 25 7 raw = fp_minmax_funct7 fmt ->
  bv_extract 12 3 raw = fp_minmax_funct3 op ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hprofile Hwait Hnone Hfs Hop Hwidth Hopkind Hfetch.
  exact (scalar_sail_board_dispatch_fp_minmax sys h s step_no txns raw tlb ic fmt op
    (bv_extract 7 5 raw) (bv_extract 15 5 raw) (bv_extract 20 5 raw)
    Hprofile Hwait Hnone Hfs (scalar_raw_fp_minmax_word raw fmt op Hop Hwidth Hopkind) Hfetch).
Qed.
