(** * Concrete-board WFI retirement after a pending interrupt *)
From Stdlib Require Import List ZArith Relations.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailStepObservation SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement StoreBuffer HartStateEquiv ClockBridge WfiEquiv WfiEquivWake
  WfiBoundary WfiEquiv_WakeMacro TryStepSuccess PCBridge FenceEquiv PrivEquiv_MretSretMacro
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessWfiWakeDecision
  IrqEquivActive IrqEquivTimerProfile IrqEquivSourceMipBridge SailIrqUpdate ScalarAccessBoardTranslationProfile
  ScalarAccessPmaRangeComposition
  ScalarAccessBoardBoundary ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardSoftwareMip ScalarAccessBoardControls ScalarAccessUpdateMip
  ScalarAccessBoardPostlude SigEquiv IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** Both sides retire the already-fetched WFI at the saved next PC. *)
Theorem scalar_sail_wfi_pending_wake_from_runs `{FloatOps} {B : Type}
    board step_no irqs mtime (bus : BusSlaveRel B)
    h b s mem s_irq body info ti tb :
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let h' := retire_waiting_wfi h in
  let final := tick_clock_state (successful_try_step_state body) in
  hart_sbuf h = [] ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  sail_run handle (Sail.run_hart_waiting step_no ST.WAIT_WFI info false)
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, mem) tb ->
  R_hart (set_wait h false) body ->
  sail_nextpc body = bv_add_Z (hart_pc h) 4 ->
  clock_gate body (ST.register_lookup sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h b
      (mkHartMacroObservation HWfiWake []) h' b /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HWfiWake /\
    R_hart h' final.
Proof.
  intros handle sampled h' final Hempty Hwait Hpending Hirq Hinitial Hirq_state
    Hbody Hrel Hnext Hcy Hir.
  pose proof (R_hart_active (set_wait h false) body Hrel eq_refl) as Hactive.
  pose proof (R_hart_no_trigger_index (set_wait h false) body Hrel) as Htrigger.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hirq) as Hirq_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hbody) as Hbody_wrapped.
  destruct (sail_macro_success_from_wfi handle step_no false
    s mem s_irq mem body mem info ti tb Hirq_wrapped Hirq_state Hbody_wrapped Hactive Htrigger)
    as (trace & Hwrapped).
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true)
    s mem false final mem trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hwake : step_waiting_wfi irqs mtime h = h').
  { unfold h'. now apply step_waiting_wfi_pending_exit. }
  assert (Hwake_outcome : waiting_wfi_outcome irqs mtime h = HWfiWake).
  { unfold waiting_wfi_outcome. now rewrite bool_decide_true by exact Hpending. }
  assert (Haction : hart_labeled_boundary_action translate_addr_direct
    (board_to_platform_cfg board 0) irqs mtime h HWfiWake HInternal h').
  { rewrite <- Hwake, <- Hwake_outcome.
    apply LabeledBoundaryWait. exact Hwait. }
  assert (Hh'empty : hart_sbuf h' = []).
  { unfold h'. cbn [retire_waiting_wfi retire_to set_wait set_csr set_pc]. exact Hempty. }
  pose proof (set_sbuf_nil_of_empty h' Hh'empty) as Hclean.
  assert (Hsource : hart_labeled_macro_step translate_addr_direct
    (board_to_platform_cfg board 0) irqs mtime bus h b
    (mkHartMacroObservation HWfiWake []) h' b).
  { rewrite <- Hclean at 1.
    replace [] with (hart_event_txns HInternal ++ map drain_txn (hart_sbuf h'))
      by (rewrite Hh'empty; cbn [hart_event_txns]; reflexivity).
    eapply LabeledMacro with (event := HInternal) (h1 := h') (b1 := b).
    - exact Hempty.
    - exact Haction.
    - constructor.
    - rewrite Hh'empty. constructor. }
  assert (Hwaiting_sample : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq ClockBridge.sail_priv_reg)
    as (t_priv & Hpriv).
  destruct (sail_retire_gate_runs reject_effects s_irq
    (ST.register_lookup ClockBridge.sail_priv_reg s_irq)) as (t_gate & Hgate).
  destruct (SailPostlude.sail_read_reg_runs reject_effects sampled
    SailPostlude.sail_hart_state_reg) as (t_status & Hstatus).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpriv) as Hpriv_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hgate) as Hgate_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hstatus) as Hstatus_board.
  assert (Hknown : exists prefix, sail_run handle
    (sail_try_step_dispatch step_no false) (s, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (body, mem) prefix).
  { eexists. unfold sail_try_step_dispatch, ST.Defs.bind0.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq|exact Hpriv_board]. }
    eapply sail_run_bind; [exact Hgate_board|].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact Hstatus_board].
      econstructor; [reflexivity|constructor]. }
    rewrite Hwaiting_sample. exact Hbody. }
  destruct Hknown as (prefix & Hknown).
  destruct (sail_macro_step_dispatch_from_run handle step_no false
    (fun _ => true) s mem false final mem trace Hmacro)
    as (step & middle & before & after & Hprefix & Htrace).
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hknown Hprefix)
    as (Hsame_step & _ & _).
  subst step.
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false
    s mem false trace HWfiWake).
  { unfold sail_macro_observes_hart_outcome.
    exists (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      false false (ST.Step_Execute (ST.Retire_Success tt, info))).
    split.
    - split; [reflexivity|]. exists (ST.Step_Execute (ST.Retire_Success tt, info)), middle, before, after.
      split; [exact Hprefix|]. split; [exact Htrace|reflexivity].
    - change (sail_architectural_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
        (ST.Step_Execute (ST.Retire_Success tt, info)) = Some HWfiWake).
      now rewrite Hinitial. }
  pose proof (scalar_retire_to_hart_agrees (set_wait h false) body Hrel Hcy Hir Htrigger)
    as Hfinal_rel.
  rewrite Hnext in Hfinal_rel.
  assert (Hretire : retire_to (set_wait h false) (bv_add_Z (hart_pc h) 4) = h').
  { unfold h'. destruct h; reflexivity. }
  rewrite Hretire in Hfinal_rel.
  exists trace. repeat first [assumption | split].
Qed.

Theorem scalar_sail_board_wfi_pending_wake_full `{FloatOps}
    ram_size sys h s step_no :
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
  R_scalar_board_boundary sys h s ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  R_wfi_boundary h s ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiWake []) h' (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace HWfiWake /\
    R_hart h' final /\
    R_scalar_board_boundary sys' h' final /\
    R_wfi_boundary h' final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys'.
Proof.
  intros board irqs mtime mem bus s_irq sampled body h' final sys'
    Hboundary Hwait Hpending HS Hsaved Hcy Hir.
  destruct (Hsaved Hwait) as (info & Hinitial & _ & Hnext).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hboundary_rel Hdevices0 Hcache0
    Hcontrols0 Hsoftware0].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hboundary_rel HS Hdevices0 Hsoftware0)
    as (t_update & Hirq & Hirq_rel & Hmip_boundary & Hirq_mask).
  assert (Hirq_state : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact Hinitial. }
  assert (Hsample_rel : R_hart h sampled).
  { unfold sampled, s_irq. now apply R_hart_sample_retirement. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq irqs mtime
    Hirq_rel HS_irq Hmip_boundary Hirq_mask) as (tw & Hw).
  rewrite bool_decide_true in Hw by exact Hpending.
  destruct (sail_run_hart_waiting_wake_success reject_effects sampled step_no ST.WAIT_WFI
    info false (ex_intro _ tw Hw)) as (tb & Hregs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hregs) as Hbody.
  pose proof (R_hart_set_wfi_active h sampled Hsample_rel) as Hbody_rel.
  assert (Hnext_body : sail_nextpc body = bv_add_Z (hart_pc h) 4).
  { unfold body, sail_wake_active_state, sail_nextpc, sampled, s_irq.
    rewrite register_lookup_set_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact Hnext. }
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
    s mem s_irq body info t_update tb Hbuffer Hwait Hpending Hirq Hinitial Hirq_state
    Hbody Hbody_rel Hnext_body Hcy_body Hir_body) as (trace & Hsource & Hmacro & Hobserved & Hhart).
  assert (Hdevices : R_sail_board_devices sys body).
  { destruct Hdevices0 as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; unfold body, sail_wake_active_state, sampled, s_irq;
        rewrite register_lookup_set_other, sample_retirement_lookup_other,
          ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption.
    - unfold R_sail_sig, body, sail_wake_active_state, sampled, s_irq in *.
      now rewrite !register_lookup_set_other, !sample_retirement_lookup_other,
        !ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hcontrols : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock body r Hin).
    pose proof (scalar_board_controls_through_irq_sample s r Hin) as Hsample_frames.
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      unfold body, sail_wake_active_state; rewrite register_lookup_set_other by reflexivity;
      exact Hsample_frames. }
  assert (Hsoftware_irq : scalar_mip_software_frame (hart_csr h) s_irq).
  { eapply scalar_software_mip_frame_of_boundary; [exact Hmip_boundary|exact Hirq_mask]. }
  assert (Hsoftware : scalar_mip_software_frame (hart_csr h') final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq).
    - reflexivity.
    - reflexivity.
    - unfold sail_mip_raw, final, body, sail_wake_active_state, sampled.
      now rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
        register_lookup_set_other, sample_retirement_lookup_other by reflexivity.
    - exact Hsoftware_irq. }
  assert (Hsource_single : scalar_source_single_hart sys).
  { exact Hsingle. }
  assert (Hsource_hart0 : sys_harts sys !! 0%nat = Some h).
  { exact Hhart0. }
  assert (Hrequests : scalar_ram_macro_requests board []).
  { constructor. }
  assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys').
  { unfold sys'. eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HWfiWake []).
    - apply scalar_sail_board_ram_trace_routes.
    - exact Hsource_single.
    - exact Hsource_hart0.
    - exact Hrequests.
    - exact Hsource. }
  assert (Hdevices_final : R_sail_board_devices sys' final).
  { apply (scalar_successful_postlude_ticks_board_devices sys). exact Hdevices. }
  assert (Hsource_tlb : hart_tlb h' = hart_tlb h).
  { unfold h'. destruct h; reflexivity. }
  assert (Hcache : R_scalar_direct_translation_cache (hart_tlb h') final).
  { rewrite Hsource_tlb. unfold final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply scalar_direct_cache_lookup_frame with (s := s).
    - unfold body, sail_wake_active_state, sampled, s_irq.
      now rewrite register_lookup_set_other, sample_retirement_lookup_other,
        ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    - exact Hcache0. }
  assert (Hboundary_final : R_scalar_board_boundary sys' h' final).
  { unfold sys'. apply (scalar_board_boundary_after_ram_step sys h s h' final (sys_ram sys)).
    - constructor; assumption.
    - exact (R_hart_sbuf_nil _ _ Hhart).
    - exact Hhart.
    - exact Hdevices_final.
    - exact Hcache.
    - exact Hcontrols.
    - exact Hsoftware. }
  assert (Hfinal_wfi : R_wfi_boundary h' final).
  { apply R_wfi_boundary_active. reflexivity. }
  exists trace. repeat first [assumption | split].
Qed.
