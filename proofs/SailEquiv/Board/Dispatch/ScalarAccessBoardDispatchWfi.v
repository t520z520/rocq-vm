(** * Clocked board dispatch of WFI entry in M and S modes *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge LrScEquiv
  WfiBoundary WfiEquiv WfiEquiv_ActiveBody EcallEbreakEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessUpdateMip ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardWfiFromFetch ScalarAccessBoardFetchReplay.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_wfi_entry `{FloatOps}
    sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = wfi_base_word ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> Hpriv Hreplay.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear (sail_mip_before_callback s)).
  { destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  pose proof (proj1 (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg
    (sail_mip_before_callback s)) Hzero_irq)) as Hcycle.
  pose proof (scalar_board_fetch_replay_base_run sys h txns wfi_base_word tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  assert (Hdecode : decode32 wfi_base_word = Some I_WFI) by (vm_compute; reflexivity).
  rewrite Hdecode in Hfetch.
  destruct (scalar_sail_board_wfi_entry_macro_from_fetch 0x80000000 sys h s step_no tlb ic txns
    ltac:(lia) Hboundary HS Hwait Hnone Hpriv Hfetch Htrace Hcycle)
    as (final & trace & _ & _ & _ & Hround & _ & Hwaiting & Hcontrols & Hreserved).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
  - exact (conj Hwaiting (Hreserved Hreservation)).
Qed.
