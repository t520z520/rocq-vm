(** * Clocked dispatch of permitted MRET and SRET at a reachable boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv ClockBridge PrivEquiv_MretSretMacro LrScEquiv
  WfiBoundary PrivEquiv_MretSret FenceEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  BoardMisaPreservation BoardEpcAlignment BoardMstatusSdPreservation
  ScalarMstatusModePreservation ActualResetRHart ScalarAccessBoardInitialBare
  ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile ScalarAccessBoardControls
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile
  SailPhysicalBus SailBoardInputs ScalarAccessUpdateMip ScalarAccessBoardReturn ScalarAccessBoardFetchReplay.

Import ListNotations.

Open Scope Z_scope.

Definition scalar_return_permitted h (sret : bool) : Prop :=
  if sret then hart_priv h = PrivM \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)
  else hart_priv h = PrivM.

Theorem scalar_sail_board_dispatch_reachable_return `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic sret :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = scalar_return_raw sret ->
  scalar_return_permitted h sret ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> Hperm Hreplay.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  pose proof (Hmisa 0%nat h Hlookup) as Hhart_misa.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  destruct (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hgva Hmpp].
  destruct (reachable_system_epc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hmepc Hsepc].
  assert (HC : bv_bit (csr_misa (hart_csr h)) 2 = true) by (rewrite Hhart_misa; reflexivity).
  assert (HM : sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))).
  { intros ->. split; [exact Hperm|]. split.
    - intro Hbits. apply Hmpp. now rewrite Hbits.
    - split; [exact Hgva|]. split; [rewrite Hhart_misa; reflexivity|].
      split; [exact Hsd|]. split; [exact Hmepc|congruence]. }
  assert (HSret : sret = true ->
    (hart_priv h = PrivM \/ (hart_priv h = PrivS /\
      bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))).
  { intros ->. split; [exact Hperm|]. split; [rewrite Hhart_misa; reflexivity|].
    split; [exact Hsd|]. split; [exact Hsepc|congruence]. }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear (sail_mip_before_callback s)).
  { destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  pose proof (scalar_board_fetch_replay_base_run sys h txns (scalar_return_raw sret) tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  rewrite scalar_return_decode_source in Hfetch.
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    (scalar_boundary_hart_related _ _ _ Hboundary) HS (scalar_boundary_devices_related _ _ _ Hboundary)
    (scalar_boundary_software_mip _ _ _ Hboundary)) as (_ & _ & Hirq_rel & _ & _).
  pose proof (R_hart_sample_retirement h (sail_mip_before_callback s) Hirq_rel) as Hsample.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)) in *.
  assert (Hcache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact (scalar_boundary_direct_cache _ _ _ Hboundary)].
    unfold sampled. rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. reflexivity. }
  assert (Hcontrols : scalar_board_sv39_controls sampled).
  { apply (scalar_board_sv39_controls_frame s sampled).
    - apply scalar_board_controls_through_irq_sample.
    - exact (scalar_boundary_controls _ _ _ Hboundary). }
  destruct (Hfetch sampled Hsample Hcache Hcontrols)
    as (Hsource & Hbus & fetched & tf & Hphysical & Htlb & Hframe).
  destruct (scalar_sail_board_return_macro_from_fetch 0x80000000 sys h s step_no sret
    tlb ic (scalar_return_raw sret) txns fetched tf Hboundary HS Hwait Hnone eq_refl Hsource Hbus Htrace
    (conj Hphysical (conj Htlb Hframe)) HM HSret
    (fun p => proj1 (scalar_board_clock_filter_bits_clear _ p Hzero_irq))
    (fun p => proj2 (scalar_board_clock_filter_bits_clear _ p Hzero_irq)))
    as (final & trace & _ & _ & _ & _ & Hround & _ & Hcontrol_final & Hwaiting & Hreserved).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrol_final).
  - exact (conj Hwaiting (Hreserved Hreservation)).
Qed.
