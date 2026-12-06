(** * Dispatch the four raw misaligned LR/SC encodings *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile
  LrScEquiv WfiBoundary ActualResetRHart BoardEnvcfgPmmPreservation
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardReachableProfile
  ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessPointerMask ScalarAccessBoardFetchReplay
  ScalarAccessLrScRawDecode ScalarAccessBoardLrScMisalignedClocked.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_base_misaligned_lrsc_encoding h s raw : Prop :=
| ScalarBaseMisalignedLr aw aq rl rd rs1 :
    decode32 raw = Some (I_LR aw aq rl rd rs1) ->
    is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = false ->
    (effective_priv (hart_csr h) (hart_priv h) AccLoad = PrivM ->
      scalar_pmm_disabled s PrivM) ->
    scalar_base_misaligned_lrsc_encoding h s raw
| ScalarBaseMisalignedSc aw aq rl rd rs1 rs2 :
    decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
    is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = false ->
    (effective_priv (hart_csr h) (hart_priv h) AccStore = PrivM ->
      scalar_pmm_disabled s PrivM) ->
    scalar_base_misaligned_lrsc_encoding h s raw.

Theorem scalar_sail_board_dispatch_reachable_misaligned_lrsc `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  scalar_base_misaligned_lrsc_encoding h s raw ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hop Hencoding Hreplay.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & _).
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s (scalar_boundary_hart_related _ _ _ Hboundary)
    Henvcfg) as [Hpmm_s Hpmm_u].
  assert (Hpmm : forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
    scalar_pmm_disabled s eff).
  { intros [] Hmachine; [exact Hpmm_u | exact Hpmm_s | exact (Hmachine eq_refl)]. }
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  assert (Hmachine : forall (delegated : bool), delegated = false ->
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\ bv_bit (csr_mstatus (hart_csr h)) 38 = false).
  { intros. exact (conj (proj1 Hstatus) Hgva). }
  assert (Hvec : forall (delegated : bool),
    let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
    bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1).
  { intros []; [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values]. }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hactive_trap : forall result code va,
    hart_wait (apply_trap (set_icache (set_tlb h tlb) ic) result code va) = false).
  { intros result code va. unfold apply_trap.
    destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity. }
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  destruct Hencoding as [aw aq rl rd rs1 Hdecode Halign Hpmm_machine |
    aw aq rl rd rs1 rs2 Hdecode Halign Hpmm_machine]; rewrite Hdecode in Hfetch.
  - destruct (scalar_sail_board_lr_misaligned_macro_from_fetch 0x80000000 sys h s step_no
      raw txns tlb ic aw aq rl rd rs1 Hboundary Hreservation HS Hwait Hnone
      ltac:(intros sampled Hhart Hcache Hcontrols _;
        destruct (Hfetch sampled Hhart Hcache Hcontrols) as (Hsource & Hbus & fetched & tf & Hrun & Htlb & Hframe);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, nil; split; [exact Hrun|]; split;
        [rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 Hop Hdecode); constructor|
          exact (conj Htlb Hframe)])
      Htrace Halign Hpaging Hsatp Hstatus (Hpmm _ Hpmm_machine)
      Hepc Hsd (Hmachine _) (Hvec _) (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
      as (final & trace & _ & _ & _ & Hround & _ & Hreserved).
    eexists _, _, final. split; [exact Hround|].
    split; [apply R_wfi_boundary_active, Hactive_trap|exact Hreserved].
  - destruct (scalar_sail_board_sc_misaligned_macro_from_fetch 0x80000000 sys h s step_no
      raw txns tlb ic aw aq rl rd rs1 rs2 Hboundary Hreservation HS Hwait Hnone
      ltac:(intros sampled Hhart Hcache Hcontrols _;
        destruct (Hfetch sampled Hhart Hcache Hcontrols) as (Hsource & Hbus & fetched & tf & Hrun & Htlb & Hframe);
        split; [exact Hsource|]; split; [exact Hbus|];
        exists fetched, tf, nil; split; [exact Hrun|]; split;
        [rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode); constructor|
          exact (conj Htlb Hframe)])
      Htrace Halign Hpaging Hsatp Hstatus (Hpmm _ Hpmm_machine)
      Hepc Hsd (Hmachine _) (Hvec _) (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
      as (final & trace & _ & _ & _ & Hround & _ & Hreserved).
    eexists _, _, final. split; [exact Hround|].
    split; [apply R_wfi_boundary_active, Hactive_trap|exact Hreserved].
Qed.
