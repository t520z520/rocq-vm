(** * Concrete-board WFI idle round after the generated no-wake branch *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailStepObservation SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement StoreBuffer HartStateEquiv ClockBridge WfiEquiv WfiEquivWake
  WfiEquiv_IdleSail WfiEquiv_EntryMacro ScalarAccessRetiredMacro
  IrqEquivActive
  ScalarAccessPmaRangeComposition ScalarAccessMacroObservation
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardWfiBoundary
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardCachePostlude
  ScalarAccessBoardSoftwareMip ScalarAccessBoardControls ScalarAccessUpdateMip
  IrqEquivUpdateFull PrivEquiv_MretSretMacro FenceEquiv SigEquiv IrqEquivTimerProfile
  IrqEquivSourceMipBridge ScalarAccessBoardTranslationProfile ScalarAccessWfiWakeDecision
  ClintEquiv_Profile PCBridge WfiBoundary ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

(** The generated no-wake branch, source timed stay, actual dispatch outcome,
    and full hart relation. The source bus state and Sail physical memory are
    deliberately separate. *)
Theorem scalar_sail_wfi_idle_macro_from_runs `{FloatOps} {B : Type}
    board step_no irqs mtime (bus : BusSlaveRel B)
    h b s mem s_irq info ti :
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let h' := tick_waiting_hart h in
  let final := tick_clock_state sampled in
  hart_sbuf h = [] ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0 ->
  irq_exit_wfi irqs = false ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  (exists tw, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled false sampled tw) ->
  R_hart h sampled ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sampled)
    (ST.register_lookup sail_priv_reg sampled) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h b
      (mkHartMacroObservation HWfiIdle []) h' b /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiIdle /\
    R_hart h' final.
Proof.
  intros handle sampled h' final Hempty Hwait Hquiet Hnoexit Hirq Hinitial Hirq_state
    Hnowake Hrel Hfilter.
  destruct (sail_run_hart_waiting_wfi_idle reject_effects sampled step_no info Hnowake)
    as (t_idle & Hidle_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hidle_regs) as Hidle.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hirq) as Hirq_wrapped.
  destruct (sail_try_step_stays_in_wfi handle step_no info s s_irq mem ti
    Hirq_wrapped Hirq_state Hnowake) as (t_step & Htry_wrapped).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Htry_wrapped) as Htry.
  destruct (sail_tick_clock_exact reject_effects sampled) as (t_clock & Hclock_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hclock_regs) as Hclock.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true)
    s mem true final mem (t_step ++ t_clock ++ [])).
  { unfold sail_macro_step, sail_macro_program, final.
    eapply sail_run_bind; [exact Htry|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hclock|constructor]. }
  assert (Hstay : step_waiting_wfi irqs mtime h = tick_waiting_hart h).
  { now apply step_waiting_wfi_timed_stay. }
  assert (Hidle_outcome : waiting_wfi_outcome irqs mtime h = HWfiIdle).
  { unfold waiting_wfi_outcome. rewrite bool_decide_eq_false_2.
    2: { intro Hneq. rewrite Hquiet in Hneq. contradiction. }
    now rewrite Hnoexit. }
  assert (Haction : hart_labeled_boundary_action translate_addr_direct
    (board_to_platform_cfg board 0) irqs mtime h HWfiIdle HInternal h').
  { unfold h'. rewrite <- Hstay, <- Hidle_outcome.
    apply LabeledBoundaryWait. exact Hwait. }
  assert (Hh'empty : hart_sbuf h' = []).
  { unfold h'. cbn [tick_waiting_hart set_csr]. exact Hempty. }
  pose proof (set_sbuf_nil_of_empty h' Hh'empty) as Hclean.
  assert (Hsource : hart_labeled_macro_step translate_addr_direct
    (board_to_platform_cfg board 0) irqs mtime bus h b
    (mkHartMacroObservation HWfiIdle []) h' b).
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
    (ST.Step_Waiting ST.WAIT_WFI) (sampled, mem) prefix).
  { eexists. unfold sail_try_step_dispatch, ST.Defs.bind0.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq|exact Hpriv_board]. }
    eapply sail_run_bind; [exact Hgate_board|].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact Hstatus_board].
      econstructor; [reflexivity|constructor]. }
    rewrite Hwaiting_sample. exact Hidle. }
  destruct Hknown as (prefix & Hknown).
  destruct (sail_macro_step_dispatch_from_run handle step_no false
    (fun _ => true) s mem true final mem (t_step ++ t_clock ++ []) Hmacro)
    as (step & middle & before & after & Hprefix & Htrace).
  pose proof (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hknown Hprefix)
    as (Hsame_step & _ & _).
  subst step.
  assert (Houtcome : sail_architectural_outcome
      (ST.HART_WAITING (ST.WAIT_WFI, info)) (ST.Step_Waiting ST.WAIT_WFI) = Some HWfiIdle)
    by reflexivity.
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false
    s mem true (t_step ++ t_clock ++ []) HWfiIdle).
  { unfold sail_macro_observes_hart_outcome. exists
      (observe_sail_macro_outcome (ST.HART_WAITING (ST.WAIT_WFI, info)) false true
        (ST.Step_Waiting ST.WAIT_WFI)).
    split.
    - split; [reflexivity|]. exists (ST.Step_Waiting ST.WAIT_WFI), middle, before, after.
      split; [exact Hprefix|]. split; [exact Htrace|].
      rewrite <- Hinitial. reflexivity.
    - exact Houtcome. }
  pose proof (R_hart_waiting_tick h sampled Hrel Hfilter) as Hfinal_rel.
  exists (t_step ++ t_clock ++ []). split; [exact Hsource|].
  split; [exact Hmacro|]. split; [exact Hobserved|exact Hfinal_rel].
Qed.

(** The board round lifts the same no-wake result through an empty source RAM
    event, the actual route schedule, and the post-tick board boundary. *)
Theorem scalar_sail_board_wfi_idle_macro_full `{FloatOps}
    ram_size sys h s step_no info :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h' := tick_waiting_hart h in
  let final := tick_clock_state sampled in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  hart_wait h = true ->
  pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0 ->
  irq_exit_wfi irqs = false ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sampled)
    (ST.register_lookup sail_priv_reg sampled) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiIdle []) h' (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem true final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem true trace HWfiIdle /\
    R_hart h' final /\
    R_scalar_board_boundary sys' h' final /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    (R_wfi_boundary h s -> R_wfi_boundary h' final) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys'.
Proof.
  intros board irqs mtime mem bus s_irq sampled h' final sys'
    Hboundary Hwait Hquiet Hnoexit HS Hinitial Hfilter.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hboundary_rel Hdevices0 Hcache0
    Hcontrols0 Hsoftware0].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hboundary_rel HS Hdevices0 Hsoftware0)
    as (t_update & Hirq & Hirq_rel & Hmip_boundary & Hirq_mask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h s_irq irqs mtime
    Hirq_rel HS_irq Hmip_boundary Hirq_mask) as (tw & Hwake).
  assert (Hnowake : exists tw, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled false sampled tw).
  { exists tw. rewrite Hquiet in Hwake. exact Hwake. }
  assert (Hirq_state : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_WAITING (ST.WAIT_WFI, info)).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact Hinitial. }
  assert (Hsample_rel : R_hart h sampled).
  { exact (R_hart_sample_retirement h s_irq Hirq_rel). }
  assert (Hdevices_irq : R_sail_board_devices sys s_irq).
  { unfold s_irq. now apply scalar_update_mip_preserves_board_devices. }
  assert (Hdevices : R_sail_board_devices sys sampled).
  { destruct Hdevices_irq as [Hclint Hsig]. constructor.
    - destruct Hclint as [Hmsip Hcmp Htime]. constructor;
        unfold sampled; rewrite sample_retirement_lookup_other by reflexivity; assumption.
    - unfold R_sail_sig in *. destruct Hsig as [Hmsip [Hmeip [Hseip Hssip]]].
      unfold sampled. repeat split;
        rewrite sample_retirement_lookup_other by reflexivity; assumption. }
  assert (Htlb : ST.register_lookup sail_tlb_reg sampled = ST.register_lookup sail_tlb_reg s).
  { unfold sampled, s_irq. rewrite sample_retirement_lookup_other by reflexivity.
    unfold sail_mip_before_callback. apply register_lookup_set_other. reflexivity. }
  assert (Hcontrols_sample : scalar_board_controls_preserved s sampled).
  { exact (scalar_board_controls_through_irq_sample s). }
  assert (Hsoftware_irq : scalar_mip_software_frame (hart_csr h) s_irq).
  { eapply scalar_software_mip_frame_of_boundary; [exact Hmip_boundary|exact Hirq_mask]. }
  assert (Hsoftware_sample : scalar_mip_software_frame (hart_csr h) sampled).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq);
      [reflexivity|reflexivity| |exact Hsoftware_irq].
    unfold sail_mip_raw, sampled. rewrite sample_retirement_lookup_other by reflexivity. reflexivity. }
  assert (Hcontrols : scalar_board_controls_preserved s final).
  { intros r Hin.
    assert (Hclock_frame : ST.register_lookup r final = ST.register_lookup r sampled).
    { unfold final, scalar_board_control_registers in *.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        now rewrite tick_clock_lookup_other by reflexivity. }
    rewrite Hclock_frame. exact (Hcontrols_sample r Hin). }
  assert (Hsoftware : scalar_mip_software_frame (hart_csr h') final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := sampled).
    - reflexivity.
    - reflexivity.
    - unfold sail_mip_raw, final. rewrite tick_clock_lookup_other by reflexivity. reflexivity.
    - exact Hsoftware_sample. }
  destruct (scalar_sail_wfi_idle_macro_from_runs board step_no irqs mtime bus h (sys_ram sys)
    s mem s_irq info t_update Hbuffer
    Hwait Hquiet Hnoexit Hirq Hinitial Hirq_state Hnowake Hsample_rel Hfilter)
    as (trace & Hsource & Hmacro & Hobserved & Hhart).
  assert (Hsource_single : scalar_source_single_hart sys).
  { exact Hsingle. }
  assert (Hsource_hart0 : sys_harts sys !! 0%nat = Some h).
  { exact Hhart0. }
  assert (Hrequests : scalar_ram_macro_requests board []).
  { constructor. }
  assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys').
  { unfold sys'. eapply scalar_sail_board_source_macro_realizes_sys_steps
      with (observation := mkHartMacroObservation HWfiIdle []).
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - exact Hsource_single.
    - exact Hsource_hart0.
    - exact Hrequests.
    - exact Hsource. }
  assert (Hdevices_final : R_sail_board_devices sys' final).
  { unfold sys', scalar_source_board_tick, scalar_source_board, final.
    destruct Hdevices as [Hclint Hsig]. constructor.
    - apply clint_clock_tick_preserves_R_hart_zero. exact Hclint.
    - unfold R_sail_sig in *. rewrite !tick_clock_lookup_other by reflexivity. exact Hsig. }
  assert (Hsource_tlb : hart_tlb h' = hart_tlb h).
  { unfold h'. destruct h; reflexivity. }
  assert (Hcache : R_scalar_direct_translation_cache (hart_tlb h') final).
  { rewrite Hsource_tlb. apply scalar_direct_cache_lookup_frame with (s := s).
    - unfold final. rewrite tick_clock_lookup_other by reflexivity. exact Htlb.
    - exact Hcache0. }
  assert (Hstart : R_scalar_board_boundary sys h s) by (constructor; assumption).
  assert (Hboundary_final : R_scalar_board_boundary sys' h' final).
  { exact (scalar_board_boundary_after_ram_step sys h s h' final (sys_ram sys) Hstart
      (R_hart_sbuf_nil _ _ Hhart) Hhart Hdevices_final Hcache Hcontrols Hsoftware). }
  assert (Hwaiting_frame : R_wfi_boundary h s -> R_wfi_boundary h' final).
  { intro Hprevious. unfold h', final. apply R_wfi_boundary_tick.
    intro Hwaiting. destruct (Hprevious Hwaiting) as (saved & Hsaved & Hraw & Hpc).
    exists saved. split.
    - unfold sail_hart_state in *. unfold sampled, s_irq.
      now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    - split; [exact Hraw|].
      unfold sail_nextpc in *. unfold sampled, s_irq.
      now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys' h' final).
  { constructor; [exact Hschedule | now exists true, trace | intros _; exact Hboundary_final]. }
  exists trace. split; [exact Hsource|]. split; [exact Hmacro|].
  split; [exact Hobserved|]. split; [exact Hhart|]. split; [exact Hboundary_final|].
  split; [exact Hexecution|]. now split.
Qed.
