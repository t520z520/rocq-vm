(** * A concrete WFI wake round at the exact PMA board boundary *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SailIrqUpdate ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement LrScEquiv WfiBoundary WfiEquivWake WfiEquiv_WakeMacro
  TryStepSuccess ClintEquiv_Profile SigEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivSourceMipBridge PrivEquiv_MretSretMacro
  ScalarAccessBoardWfiWake ScalarAccessWfiWakeDecision ScalarAccessUpdateMip ScalarAccessPmaRangeComposition
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardSoftwareMip ScalarAccessDirectTranslationCache ScalarAccessBoardClockProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardPostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_wake_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let body := sail_wake_active_state sampled in
  let h' := retire_waiting_wfi h in
  let final := tick_clock_state (successful_try_step_state body) in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiWake []) h' (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace HWfiWake /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final.
Proof.
  intros board irqs mtime mem bus s_irq sampled body h' final sys' Hboundary Hwait Hpending.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hsaved Hreserve Hzero Hmisa Hid].
  destruct (Hsaved Hwait) as (info & Hinitial & _ & Hnext).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hirq & Hirq_rel & Hinputs & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq irqs mtime
    Hirq_rel HS_irq Hinputs Hmask) as (tw & Hwake).
  rewrite bool_decide_true in Hwake by exact Hpending.
  destruct (sail_run_hart_waiting_wake_success reject_effects sampled step_no ST.WAIT_WFI info false
    (ex_intro _ tw Hwake)) as (t_body & Hregs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hregs) as Hbody.
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (R_hart_set_wfi_active h sampled Hsample) as Hbody_rel.
  assert (Hirq_state : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hbody_lookup : forall r,
    ST.register_beq r SailPostlude.sail_hart_state_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Hstate Hinc Hmip. unfold body, sail_wake_active_state, sampled, s_irq.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by assumption. }
  assert (Hnext_body : sail_nextpc body = bv_add_Z (hart_pc h) 4).
  { unfold sail_nextpc in *. now rewrite Hbody_lookup by reflexivity. }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcy Hir].
  assert (Hcy_body :
    clock_gate body (ST.register_lookup sail_priv_reg body) =
      negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold body, sail_wake_active_state, clock_gate, sampled.
    rewrite !register_lookup_set_other, !sample_retirement_lookup_other by reflexivity.
    exact (clock_gate_agrees _ _ _ (R_hart_counter_inhibit _ _ Hirq_rel) Hcy). }
  assert (Hir_body :
    ST.register_lookup sail_minstret_increment_reg body =
      negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold body, sail_wake_active_state, sampled.
    rewrite register_lookup_set_other by reflexivity. rewrite sample_retirement_latch.
    exact (retire_gate_agrees _ _ _ (R_hart_counter_inhibit _ _ Hirq_rel) Hir). }
  destruct (scalar_sail_wfi_pending_wake_from_runs board step_no irqs mtime bus h (sys_ram sys)
    s mem s_irq body info t_update t_body Hbuffer Hwait Hpending Hirq Hinitial Hirq_state
    Hbody Hbody_rel Hnext_body Hcy_body Hir_body) as (trace & Hsource & Hrun & Houtcome & Hrelated).
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys').
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HWfiWake []); try eassumption.
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - constructor. }
  assert (Hfinal_controls : scalar_exact_board_sv39_controls ram_size final).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. unfold scalar_exact_board_sv39_control_registers in Hin. simpl in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; unfold final;
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity;
      apply Hbody_lookup; reflexivity. }
  assert (Hdevices_final : R_sail_board_devices sys' final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by reflexivity; assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by reflexivity. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr h') final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, final, body, sail_wake_active_state, sampled.
      now rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
        register_lookup_set_other, sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  exists trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [exact Houtcome|]. split; [exact Hschedule|].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h']> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
  - change (R_scalar_direct_translation_cache (hart_tlb h) final).
    unfold final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply scalar_direct_cache_lookup_frame with (s := s); [apply Hbody_lookup; reflexivity|exact Hcache].
  - apply R_wfi_boundary_active. reflexivity.
  - change (R_sail_reservation (hart_reservation h) final).
    unfold R_sail_reservation in *. unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, Hbody_lookup by reflexivity.
    exact Hreserve.
  - unfold scalar_board_clock_filters_clear, final.
    rewrite !tick_clock_lookup_other, !successful_try_step_state_lookup_other, !Hbody_lookup by reflexivity.
    exact Hzero.
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hschedule Hmisa).
  - unfold final.
    now rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, Hbody_lookup by reflexivity.
Qed.
