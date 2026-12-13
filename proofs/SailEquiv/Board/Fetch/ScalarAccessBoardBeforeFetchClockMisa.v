(** * Preserve the clock and MISA profile before instruction fetch *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv ClockBridge WfiBoundary WfiEquivWake WfiEquiv_EntryMacro
  IrqEquivTimerProfile IrqEquivPriorityDispatch IrqEquivUpdateFull IrqEquivSelect
  IrqEquivTrapBoundary TryStepSuccess ScalarAccessBoardPostlude
  ScalarAccessUpdateMip ScalarAccessBoardBoundary ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardWfiIdle ScalarAccessBoardWfiWake ScalarAccessBoardMachineIrq
  ScalarAccessBoardSupervisorIrq ScalarAccessBoardBeforeFetchRouted
  ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart ScalarAccessSupervisorInterruptRun
  ScalarAccessTrappedMacro PCBridge BoardTrapVectorModes ScalarMstatusModePreservation
  BoardMstatusGvaPreservation BoardMstatusSdPreservation BoardHartInvariant
  ScalarAccessBoardWaiting ScalarAccessPendingInterruptUnique ScalarAccessBoardIrqReservation
  LrScEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Ltac before_fetch_sample_frame :=
  rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
    by reflexivity; reflexivity.

Local Lemma scalar_board_wfi_idle_counter_frame s :
  scalar_board_counter_filter_frame s
    (tick_clock_state (sample_retirement_state (sail_mip_before_callback s))).
Proof.
  split; rewrite tick_clock_lookup_other by reflexivity; before_fetch_sample_frame.
Qed.

Local Lemma scalar_board_wfi_wake_counter_frame s :
  scalar_board_counter_filter_frame s
    (tick_clock_state (successful_try_step_state
      (sail_wake_active_state (sample_retirement_state (sail_mip_before_callback s))))).
Proof.
  split; unfold sail_wake_active_state;
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
      register_lookup_set_other by reflexivity;
    before_fetch_sample_frame.
Qed.

Local Lemma scalar_board_machine_irq_counter_frame h s irq :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let inner := machine_irq_post_state (sail_interrupt_of irq) sampled (hart_pc h) in
  scalar_board_counter_filter_frame s
    (tick_clock_state (interrupt_try_step_state (put_sail_nextpc inner (hart_pc next)))).
Proof.
  cbn zeta. split;
    rewrite scalar_trap_macro_lookup_other by reflexivity;
    rewrite machine_irq_post_state_frame by discriminate;
    before_fetch_sample_frame.
Qed.

Local Lemma scalar_board_supervisor_irq_counter_frame h s irq :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let inner := supervisor_interrupt_store_state sampled (hart_priv h) (sail_pc sampled)
    (Sail.interruptType_bits_forwards (sail_interrupt_of irq)) in
  scalar_board_counter_filter_frame s
    (tick_clock_state (interrupt_try_step_state (put_sail_nextpc inner (hart_pc next)))).
Proof.
  cbn zeta. split;
    rewrite scalar_trap_macro_lookup_other by reflexivity;
    rewrite supervisor_interrupt_store_state_frame by discriminate;
    before_fetch_sample_frame.
Qed.

(** Instructions and device rounds preserve the trap CSRs needed at the next
    interrupt. The current-PC legalization premise is supplied separately. *)
Lemma scalar_board_reachable_before_fetch_trap_conditions `{FloatOps}
    board pc dtb ram disk sectors sys h :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! 0%nat = Some h ->
  legalize_epc (hart_pc h) = hart_pc h ->
  forall irq,
    let cs := hart_csr h in
    let target := sail_target_of_source_irq cs (hart_priv h) irq in
    (target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) /\
    legalize_epc (hart_pc h) = hart_pc h /\
    mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs.
Proof.
  intros Hreach Hlookup Hepc irq cs target.
  pose proof (reachable_system_trap_vector_modes_supported board pc dtb ram disk sectors
    sys Hreach 0%nat h Hlookup) as [HM HS].
  pose proof (reachable_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors
    sys Hreach 0%nat h Hlookup) as Hmode.
  pose proof (reachable_board_hart_gva_clear board pc dtb ram disk sectors
    sys Hreach 0%nat h Hlookup) as Hgva.
  pose proof (reachable_system_mstatus_sd_synced board pc dtb ram disk sectors
    sys Hreach 0%nat h Hlookup) as Hsd.
  split.
  - intros _. split.
    + now apply mtvec_mode_supported_values.
    + split; [exact (proj1 Hmode)|exact Hgva].
  - split.
    + intros _. now apply stvec_mode_supported_values.
    + split; assumption.
Qed.

(** The reachable profile supplies the MISA-S and counter-filter premises for
    every branch. The remaining source assumptions concern IRQ trap entry. *)
Theorem scalar_sail_board_before_fetch_reservation_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let selected := select_pending_interrupt cs (hart_priv h) irqs mtime in
  R_scalar_board_reachable_profile sys h s ->
  R_wfi_boundary h s ->
  (forall irq, hart_wait h = false -> selected = Some irq ->
    let target := sail_target_of_source_irq cs (hart_priv h) irq in
    (target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) /\
    legalize_epc (hart_pc h) = hart_pc h /\
    mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs) ->
  (hart_wait h = true \/ exists irq, selected = Some irq) ->
  exists outcome next finish trace,
    let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
    let waiting := hart_wait next in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation outcome []) next sys /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting finish mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem waiting trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' next finish /\
    R_scalar_board_reachable_profile sys' next finish /\
    R_wfi_boundary next finish /\
    (R_sail_reservation (hart_reservation h) s ->
      R_sail_reservation (hart_reservation next) finish).
Proof.
  intros board cfg irqs mtime mem bus cs selected Hprofile Hsaved Hirq Hbefore.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile)
    as (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  change (scalar_sail_misa_bit_enabled s Sail._get_Misa_S) in HS.
  pose proof (fun p => scalar_board_clock_filter_bits_clear s p Hzero) as Hfilters.
  set (s_irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq
    (ST.register_lookup sail_priv_reg s_irq) Hzero_irq) as [Hcy Hir].
  assert (Hwaiting : hart_wait h = true ->
    Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0") /\
    (pending_interrupts cs irqs mtime <> Z_to_bv 64 0 ->
      Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
        (ST.register_lookup sail_priv_reg s_irq) = ('b"0"))).
  { intros _. split; [exact Hcy|intros _; exact Hir]. }
  destruct (scalar_sail_board_before_fetch_routed_macro ram_size sys h s step_no
    Hboundary Hsaved HS Hwaiting
    ltac:(intros irq Hwait Hsel; destruct (Hirq irq Hwait Hsel) as (HM & HSp & Hepc & Hsd);
      exact (conj HM (conj HSp (conj Hepc (conj Hsd (proj1 (Hfilters _))))))) Hbefore)
    as (outcome & next & finish & trace & Hsource & Hsail & Hobs & Hexec & _ & Hnew_saved & _ & Hunique).
  assert (Hframe : scalar_board_counter_filter_frame s finish /\
      (R_sail_reservation (hart_reservation h) s ->
       R_sail_reservation (hart_reservation next) finish)).
  { destruct (hart_wait h) eqn:Hwait.
    - assert (Hnoexit : irq_exit_wfi irqs = false) by reflexivity.
      destruct (scalar_waiting_source_unique bus cfg irqs mtime h sys _ _ _
        Hwait Hnoexit Hsource) as (_ & Hnext & _).
      unfold step_waiting_wfi in Hnext. fold cs in Hnext. rewrite Hnoexit in Hnext.
      destruct (decide (pending_interrupts cs irqs mtime = Z_to_bv 64 0)) as [Hquiet|Hpending].
      + destruct (Hsaved Hwait) as (info & Hinitial & _).
        pose proof (proj1 (scalar_board_clock_bits_after_sampling s
          (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)) Hzero)) as Hsample.
        destruct (scalar_sail_board_wfi_idle_macro_full ram_size sys h s step_no info
          Hboundary Hwait Hquiet eq_refl HS Hinitial Hsample) as (t & _ & Hidle & _).
        destruct (Hunique _ _ _ _ Hidle) as (_ & Hfinish & _).
        rewrite <- Hfinish. split; [apply scalar_board_wfi_idle_counter_frame|].
        assert (Htest : bool_decide (pending_interrupts cs irqs mtime <> Z_to_bv 64 0)
            = false) by (apply bool_decide_false; tauto).
        rewrite Htest in Hnext. rewrite Hnext. intro Hreservation.
        unfold R_sail_reservation in *. change (hart_reservation (tick_waiting_hart h))
          with (hart_reservation h).
        rewrite tick_clock_lookup_other by reflexivity. unfold s_irq.
        rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
          by reflexivity. exact Hreservation.
      + destruct (scalar_sail_board_wfi_pending_wake_full ram_size sys h s step_no
          Hboundary Hwait Hpending HS Hsaved Hcy Hir) as (t & _ & Hwake & _).
        destruct (Hunique _ _ _ _ Hwake) as (_ & Hfinish & _).
        rewrite <- Hfinish. split; [apply scalar_board_wfi_wake_counter_frame|].
        assert (Htest : bool_decide (pending_interrupts cs irqs mtime <> Z_to_bv 64 0)
            = true) by now apply bool_decide_true.
        rewrite Htest in Hnext. rewrite Hnext. intro Hreservation.
        unfold R_sail_reservation in *. change (hart_reservation (retire_waiting_wfi h))
          with (hart_reservation h).
        unfold sail_wake_active_state. unfold s_irq.
        rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
          register_lookup_set_other, sample_retirement_lookup_other,
          ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
        exact Hreservation.
    - destruct Hbefore as [Hnow|[irq Hselected]]; [discriminate|].
      destruct (Hirq irq ltac:(first [exact Hwait|reflexivity]) Hselected)
        as (HM & HSp & Hepc & Hsd).
      destruct (scalar_pending_interrupt_source_unique bus cfg irqs mtime h sys _ _ _ irq
        ltac:(first [exact Hwait|reflexivity]) Hselected Hsource) as (_ & Hnext & _).
      assert (Htarget : sail_target_of_source_irq cs (hart_priv h) irq = ST.Machine \/
          sail_target_of_source_irq cs (hart_priv h) irq = ST.Supervisor).
      { unfold sail_target_of_source_irq. destruct (hart_priv h); [| |now left];
          destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
          [now right | now left | now right | now left]. }
      destruct Htarget as [Hmachine|Hsupervisor].
      + destruct (HM Hmachine) as (Hvector & Hmpv & Hgva).
        destruct (scalar_sail_board_machine_interrupt_macro ram_size sys h s step_no irq
          Hboundary HS Hwait Hselected Hmachine Hvector Hepc Hmpv Hgva Hsd
          (proj1 (Hfilters ST.Machine))) as (t & _ & Hmachine_run & _).
        destruct (Hunique _ _ _ _ Hmachine_run) as (_ & Hfinish & _).
        rewrite <- Hfinish. split; [apply scalar_board_machine_irq_counter_frame|].
        rewrite Hnext. apply scalar_machine_irq_reservation_frame.
      + destruct (scalar_sail_board_supervisor_interrupt_macro ram_size sys h s step_no irq
          Hboundary HS Hwait Hselected Hsupervisor (HSp Hsupervisor) Hepc Hsd
          (proj1 (Hfilters ST.Supervisor))) as (t & _ & Hsupervisor_run & _).
        destruct (Hunique _ _ _ _ Hsupervisor_run) as (_ & Hfinish & _).
        rewrite <- Hfinish. split; [apply scalar_board_supervisor_irq_counter_frame|].
        rewrite Hnext. apply scalar_supervisor_irq_reservation_frame. }
  destruct Hframe as [Hframe Hreservation].
  lazymatch type of Hexec with
  | scalar_board_macro_execution _ _ _ _ _ ?sys' _ _ =>
      assert (Hclock : scalar_board_clocked_macro_execution board step_no sys h s sys' next finish)
  end.
  { constructor; assumption. }
  exists outcome, next, finish, trace.
  split; [exact Hsource|]. split; [exact Hsail|]. split; [exact Hobs|].
  split; [exact Hclock|]. split; [|exact (conj Hnew_saved Hreservation)].
  eapply scalar_board_clocked_macro_preserves_reachable_profile; eassumption.
Qed.

Theorem scalar_sail_board_before_fetch_clock_misa_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let selected := select_pending_interrupt cs (hart_priv h) irqs mtime in
  R_scalar_board_reachable_profile sys h s ->
  R_wfi_boundary h s ->
  (forall irq, hart_wait h = false -> selected = Some irq ->
    let target := sail_target_of_source_irq cs (hart_priv h) irq in
    (target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) /\
    legalize_epc (hart_pc h) = hart_pc h /\
    mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs) ->
  (hart_wait h = true \/ exists irq, selected = Some irq) ->
  exists outcome next finish trace,
    let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
    let waiting := hart_wait next in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation outcome []) next sys /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting finish mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem waiting trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' next finish /\
    R_scalar_board_reachable_profile sys' next finish /\
    R_wfi_boundary next finish.
Proof.
  intros board cfg irqs mtime mem bus cs selected Hprofile Hsaved Hirq Hbefore.
  destruct (scalar_sail_board_before_fetch_reservation_macro ram_size sys h s step_no
    Hprofile Hsaved Hirq Hbefore)
    as (outcome & next & finish & trace & Hsource & Hsail & Hobs & Hclock & Hprofile' & Hsaved' & _).
  exists outcome, next, finish, trace.
  exact (conj Hsource (conj Hsail (conj Hobs (conj Hclock (conj Hprofile' Hsaved'))))).
Qed.
