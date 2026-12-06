(** * WFI entry macro from matched source and generated runs *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailScalarPhysicalBus
  SeqMacroOutcome SeqMacro StoreBuffer BoundaryOutcomeAgreement ScalarAccessMacroObservation
  ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition HartStateEquiv
  ClockBridge PCBridge WfiEquiv WfiEquiv_EntryMacro IrqEquivActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

(** The fetched WFI body and its actual generated run are explicit premises;
    this small adapter assembles them into the source labeled macro, generated
    try_step/clock macro, outcome observation, and post-state hart relation. *)
Theorem scalar_sail_wfi_entry_macro_from_runs `{FloatOps} {B : Type}
    board step_no irqs mtime (bus : BusSlaveRel B)
    h b b' txns len raw tlb1 ic1 s mem s_irq irq_mem s_body body_mem info ti tb :
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let h_body := set_icache (set_tlb h tlb1) ic1 in
  let h' := enter_wfi cfg h_body len in
  let s_wait := sail_wfi_wait_state s_body info in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1) ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  cfg_wfi_is_nop cfg = false ->
  bus_txns_step bus txns b b' ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, irq_mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, irq_mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, body_mem) tb ->
  R_hart h_body s_body ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_wait)
    (ST.register_lookup sail_priv_reg s_wait) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h b
      (mkHartMacroObservation HWfiEntered txns) h' b' /\
    sail_macro_step handle step_no false (fun _ => true)
      s mem true (tick_clock_state s_wait) body_mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    R_hart h' (tick_clock_state s_wait).
Proof.
  intros cfg handle h_body h' s_wait Hempty Hwait Hselect Hfetch Hpriv Hnop Hbus
    Hirq Hinitial_active Hactive Hbody Hrel Hfilter.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hirq) as Hirq_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hbody) as Hbody_wrapped.
  assert (Hbody_wait : hart_wait h_body = false) by exact Hwait.
  pose proof (R_hart_active h_body s_body Hrel Hbody_wait) as Hbody_active.
  destruct (sail_try_step_enter_wfi_wait_from_body handle step_no false
    s mem s_irq irq_mem s_body body_mem info ti tb Hirq_wrapped Hactive
    Hbody_wrapped Hbody_active) as (t_step & Htry_wrapped).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Htry_wrapped) as Htry.
  destruct (sail_tick_clock_exact reject_effects s_wait) as (t_clock & Hclock_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board body_mem _ _ _ _ _ _ Hclock_regs) as Hclock.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true)
    s mem true (tick_clock_state s_wait) body_mem (t_step ++ t_clock ++ [])).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Htry|]. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hclock|constructor]. }
  assert (Hsource_step : hart_step_using translate_addr_direct
    (HartOutcome * HartEvent)%type (fun outcome event => (outcome, event))
    cfg irqs mtime h (HWfiEntered, HBus txns) h').
  { change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (wfi_entry_outcome cfg, HBus txns) (enter_wfi cfg h_body len)).
    unfold wfi_entry_outcome. rewrite Hnop.
    eapply StepUsing_WFI; [exact Hwait|exact Hselect|exact Hfetch|exact Hpriv]. }
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h b
    (mkHartMacroObservation HWfiEntered txns) h' b').
  { assert (Hh'empty : hart_sbuf h' = []).
    { unfold h', enter_wfi. rewrite Hnop.
      cbn [tick_waiting_hart set_wait hart_sbuf set_csr]. exact Hempty. }
    pose proof (set_sbuf_nil_of_empty h' Hh'empty) as Hclean.
    rewrite <- Hclean at 1.
    replace txns with (hart_event_txns (HBus txns) ++
      map drain_txn (hart_sbuf (enter_wfi cfg h_body len)))
      by (cbn; rewrite Hempty; rewrite app_nil_r; reflexivity).
    eapply LabeledMacro with (event := HBus txns) (h1 := enter_wfi cfg h_body len) (b1 := b').
    - exact Hempty.
    - apply LabeledBoundaryBus. exact Hsource_step.
    - exact Hbus.
    - unfold enter_wfi. rewrite Hnop.
      cbn [tick_waiting_hart set_wait hart_sbuf set_csr].
      unfold h_body. cbn [set_icache set_tlb hart_sbuf]. rewrite Hempty. constructor. }
  assert (Hrelated : R_hart h' (tick_clock_state s_wait)).
  { unfold h', cfg, s_wait. apply R_hart_wfi_entry_tick; assumption. }
  assert (Houtcome : sail_architectural_outcome
      (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) = Some HWfiEntered).
  { rewrite Hinitial_active. reflexivity. }
  pose proof (sail_scalar_macro_observes_active board step_no false
    (fun _ => true)
    s mem s_irq irq_mem s_body body_mem (tick_clock_state s_wait) body_mem
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) true ti tb
    (t_step ++ t_clock ++ []) HWfiEntered Hirq Hactive Hbody Hmacro Houtcome)
    as Hobserved.
  exists (t_step ++ t_clock ++ []). split; [exact Hsource|].
  split; [exact Hmacro|]. split; [exact Hobserved|exact Hrelated].
Qed.
