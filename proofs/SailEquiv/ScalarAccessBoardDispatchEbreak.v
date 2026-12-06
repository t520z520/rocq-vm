(** * Clocked board dispatch of the base software breakpoint *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv MachineRegisterEquiv
  ClockBridge PCBridge LrScEquiv WfiBoundary EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro
  IrqEquivTimerProfile BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation ActualResetRHart
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardAmoMisaligned ScalarAccessBoardLrScMisaligned
  ScalarAccessOrdinaryTrapHandler ScalarAccessPmaRangeComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_reachable_ebreak `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = sync_instruction_word MachineEbreak ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> Hreplay.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  destruct (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hmpv _].
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  pose proof (scalar_board_fetch_replay_base_run sys h txns
    (sync_instruction_word MachineEbreak) tlb ic Hreplay) as Hfetch.
  destruct Hreplay as [Htrace _].
  assert (Hsource_decode : decode32 (sync_instruction_word MachineEbreak) = Some I_EBreak) by reflexivity.
  rewrite Hsource_decode in Hfetch.
  destruct (scalar_sail_board_address_trap_macro_from_fetch 0x80000000 sys h s step_no
    (sync_instruction_word MachineEbreak) txns tlb ic I_EBreak (ST.EBREAK tt) (hart_pc h)
    ExcBreakpoint (ST.E_Breakpoint ST.Brk_Software) Hboundary HS Hwait Hnone
    ltac:(intros sampled Hhart Hcache Hcontrols _;
      destruct (Hfetch sampled Hhart Hcache Hcontrols) as (Hsource & Hbus & fetched & tf & Hrun & Htlb & Hframe);
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf, nil; split; [exact Hrun|]; split;
      [rewrite sail_decode_sync_instruction; constructor|exact (conj Htlb Hframe)])
    Htrace ScalarSoftwareBreakpoint
    ltac:(intros body Hrelated _ _;
      pose proof (R_hart_privilege _ _ Hrelated) as Hpriv;
      change (ST.register_lookup sail_priv_reg_eb body = sail_privilege_of (hart_priv h)) in Hpriv;
      assert (Hpc : sail_pc body = hart_pc h) by (symmetry; exact (R_hart_pc _ _ Hrelated));
      assert (Hctx : ebreak_ctx (sail_privilege_of (hart_priv h)) (sail_pc body) =
        scalar_address_exception_context (ST.E_Breakpoint ST.Brk_Software) (hart_pc h))
        by (rewrite Hpc; destruct (hart_priv h); reflexivity);
      destruct (sail_execute_EBREAK_runs body _ Hpriv) as (te & Hexecute);
      change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexecute;
      rewrite Hctx, <- Hpriv in Hexecute;
      exists te; exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical _ _ _ _ _ _ _ _ Hexecute))
    ltac:(intro Hsource; eapply StepUsing_EBreak; eassumption)
    Hepc Hsd ltac:(intros _; exact (conj Hmpv Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values])
    (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
    as (final & trace & _ & _ & _ & Hround & _ & Hcontrols & Hreserve).
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols).
  - split.
    + apply R_wfi_boundary_active. unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?].
      reflexivity.
    + unfold R_sail_reservation in *. rewrite Hreserve, Hreservation.
      unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity.
Qed.
