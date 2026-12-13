(** * Clocked dispatch of the all-address, all-ASID SFENCE.VMA *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  IrqEquivTimerProfile IrqEquivUpdateFull LrScEquiv WfiBoundary
  ScalarAccessUpdateMip ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessSfenceAllDecode ScalarAccessBoardSfenceAll ScalarAccessBoardFetchReplay.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_sfence_all `{FloatOps}
    sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = scalar_sfence_all_word ->
  scalar_sfence_allowed h ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> Hallowed Hreplay.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear (sail_mip_before_callback s)).
  { destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg
    (sail_mip_before_callback s)) Hzero_irq) as [Hcycle Hretire].
  pose proof (scalar_board_fetch_replay_base_run sys h txns scalar_sfence_all_word tlb ic Hreplay)
    as Hfetch.
  destruct Hreplay as [Htrace _].
  rewrite scalar_sfence_all_decode_source in Hfetch.
  destruct (scalar_sail_board_sfence_all_macro_from_fetch 0x80000000 sys h s step_no tlb ic txns
    Hboundary HS Hwait Hnone Hallowed
    ltac:(intros fetched Hmisa_fetched; apply sail_scalar_sfence_all_decode_runs; now rewrite Hmisa_fetched)
    Hfetch Htrace Hcycle Hretire)
    as (final & trace & _ & _ & _ & Hround & _ & Hcontrols & Hwaiting & Hreserved).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
  - exact (conj Hwaiting (Hreserved Hreservation)).
Qed.
