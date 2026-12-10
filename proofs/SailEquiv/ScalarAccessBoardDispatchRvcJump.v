(** * Clocked board dispatch for RV64 compressed jump C.J *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  WfiBoundary JumpAlignment LrScEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessUpdateMip ScalarAccessBoardRvcJump
  ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockProfile
  ClockBridge
  ScalarAccessBoardReservationProfile.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_c_j `{FloatOps}
    sys h s step_no txns half tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 2 half = Z_to_bv 2 1 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
    (ST.F_RVC half) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board [Hprofile Hreservation] Hwait Hnone Hq Hf [Htrace [_ Hreplay]].
  pose proof (scalar_board_reachable_profile_misa sys h s Hprofile) as Hmisa.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile) as
    (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (HC : sail_misa_c_enabled s).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear irq (ST.register_lookup sail_priv_reg irq)
    Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_sail_board_c_j_macro_frames_from_fetch 0x80000000 sys h s step_no
    half tlb ic txns (proj1 (proj1 Hprofile)) HS HC Hwait Hnone Hq Hf
    (fun sampled Hhart Hcache Hcontrols =>
      match Hreplay sampled Hhart Hcache Hcontrols with
      | conj Hsrc (conj Hbus (ex_intro _ fetched (ex_intro _ tf (conj Hsail (conj _ (conj Htlb Hframe)))))) =>
          conj Hsrc (conj Hbus (ex_intro _ fetched (ex_intro _ tf (conj Hsail (conj Htlb Hframe)))))
      end)
    Htrace Hcycle Hretire)
    as (final & trace & _ & _ & _ & Hround & _ & Hcontrols & Hreserve).
  eexists _, _, final.
  refine (conj (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols) _).
  assert (Hkeep :
    hart_wait (write_xreg (set_icache (set_tlb h tlb) ic) rvc_x0 (bv_add_Z (hart_pc h) 2)) =
      hart_wait h /\
    hart_reservation (write_xreg (set_icache (set_tlb h tlb) ic) rvc_x0 (bv_add_Z (hart_pc h) 2)) =
      hart_reservation h).
  { unfold write_xreg. destruct (bool_decide (bv_unsigned rvc_x0 = 0)); split; reflexivity. }
  split.
  - apply R_wfi_boundary_active. exact (eq_trans (proj1 Hkeep) Hwait).
  - unfold R_sail_reservation in *.
    exact (eq_trans Hreserve (eq_trans Hreservation (eq_sym (proj2 Hkeep)))).
Qed.
