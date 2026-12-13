(** * Pair the source interrupt with the actual generated board round *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import StoreBuffer SailBridge SailRun SailEarlyReturn
  SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivActive
  IrqEquivSelect IrqEquivPriorityDispatch IrqEquivTimerProfile IrqEquivUpdateFull
  IrqEquivSourceMipBridge IrqEquivTrapBoundary ScalarAccessSampledNoIrq
  ScalarAccessNoIrqDispatch PrivEquiv_MretSretMacro ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition
  ScalarAccessMacroObservation TryStepIllegal ScalarAccessUpdateMip
  ScalarAccessBoardBoundary ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_sail_sampled_interrupt_dispatch board h s mem irqs mtime irq :
  let sampled := sample_retirement_state s in
  let cs := hart_csr h in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = Some irq ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
    (sampled, mem) (Some (sail_interrupt_of irq, sail_target_of_source_irq cs (hart_priv h) irq))
    (sampled, mem) tr.
Proof.
  intros sampled cs Hrel HS Hmip Hmask Hselected.
  assert (Hsample : R_hart h sampled) by now apply R_hart_sample_retirement.
  assert (HS_sample : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled))
      ('b"1") = true).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hboundary : source_sail_mip_boundary cs irqs mtime sampled).
  { now apply scalar_sample_retirement_mip_boundary. }
  assert (Hsample_mask : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem irqs mtime
    Hsample HS_sample Hboundary Hsample_mask) as (tr & Hdispatch).
  unfold cs in Hselected. rewrite Hselected in Hdispatch. now exists tr.
Qed.

Local Ltac scalar_irq_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_irq_active_reg :=
  eapply run_lift_then_catch; [scalar_irq_reject_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Lemma scalar_sail_run_hart_active_pending_interrupt board mem s step_no intr priv tr :
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) (Some (intr, priv)) (s, mem) tr ->
  exists tr', sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Pending_Interrupt (intr, priv)) (s, mem) tr'.
Proof.
  intro Hdisp. unfold Sail.run_hart_active. eexists.
  scalar_irq_active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_irq_active_reg.
  eapply run_lift_then_catch; [scalar_irq_reject_extra | exact Hdisp | cbn beta iota zeta].
  cbn [ST.Defs.bind0 ST.Defs.early_return ST.Defs.throw ST.Defs.catch_early_return
       ST.Defs.try_catch ST.Defs.bind ST.Interface.iMon_bind].
  econstructor.
Qed.

Theorem scalar_sail_interrupt_macro_from_handler board step_no exit_wait
    s mem s_irq s_trap irq priv ti tb th :
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let intr := sail_interrupt_of irq in
  let final := tick_clock_state (interrupt_try_step_state s_trap) in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Pending_Interrupt (intr, priv)) (sampled, mem) tb ->
  sail_run handle (Sail.handle_interrupt intr priv) (sampled, mem) tt (s_trap, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  exists trace,
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace outcome /\
    ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg s_trap.
Proof.
  intros handle sampled intr final outcome Hirq Hactive Hbody Hhandler Hafter Hno_trigger.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) as Hirq_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hbody) as Hbody_wrapped.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler) as Hhandler_wrapped.
  destruct (sail_try_step_interrupt_from_handler handle step_no exit_wait
    s mem s_irq mem sampled mem s_trap mem intr priv ti tb th
    Hirq_wrapped Hactive Hbody_wrapped Hhandler_wrapped Hafter Hno_trigger)
    as (t_step & Hstep_wrapped).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hstep_wrapped) as Hstep.
  destruct (sail_tick_clock_exact reject_effects (interrupt_try_step_state s_trap))
    as (t_clock & Hclock).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hclock)
    as Hclock_board.
  assert (Hmacro : sail_macro_step handle step_no exit_wait (fun _ => true)
      s mem false final mem (t_step ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hstep|].
    cbn beta iota. eapply sail_run_bind; [exact Hclock_board|constructor]. }
  exists (t_step ++ (t_clock ++ [])). split; [exact Hmacro|]. split.
  - eapply sail_scalar_macro_observes_active; try eassumption.
    unfold intr, outcome. destruct irq; reflexivity.
  - apply interrupt_tick_minstret.
Qed.

Lemma scalar_source_interrupt_macro `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h mem irq :
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h mem
    (mkHartMacroObservation outcome []) next mem.
Proof.
  intros outcome next Hempty Hwait Hselect.
  assert (Hnext_empty : hart_sbuf next = []).
  { unfold next. now rewrite hart_sbuf_apply_trap. }
  rewrite <- (set_sbuf_nil_of_empty next Hnext_empty) at 1.
  replace ([] : list BusTxn) with (hart_event_txns HInternal ++ map drain_txn (hart_sbuf next))
    by now rewrite Hnext_empty.
  eapply LabeledMacro with (event := HInternal) (h1 := next) (b1 := mem).
  - exact Hempty.
  - unfold outcome, next. now apply LabeledBoundaryInterrupt.
  - constructor.
  - rewrite Hnext_empty. constructor.
Qed.

(** The handler certificate concerns trap state and the board frame. The
    generated dispatch, short circuit, clock and source routing are derived. *)
Theorem scalar_sail_board_interrupt_from_handler `{FloatOps}
    ram_size sys h s step_no irq s_trap :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let final := tick_clock_state (interrupt_try_step_state s_trap) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  (exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.handle_interrupt (sail_interrupt_of irq) target)
    (sampled, mem) tt (s_trap, mem) tr) ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  R_scalar_board_boundary sys' next final ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys'.
Proof.
  intros board cfg irqs mtime mem bus s_irq sampled target outcome next final sys'
    Hboundary HS Hwait Hselect Hactive (th & Hhandler) Hafter Hno_trigger Hfinal.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdevices Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
      ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sail_sampled_interrupt_dispatch board h s_irq mem irqs mtime irq
    Hirq_rel HS_irq Hmip Hmask Hselect) as (td & Hdisp).
  destruct (scalar_sail_run_hart_active_pending_interrupt board mem sampled step_no
    (sail_interrupt_of irq) target td Hdisp) as (tb & Hbody).
  destruct (scalar_sail_interrupt_macro_from_handler board step_no false
    s mem s_irq s_trap irq target ti tb th Hirq Hactive_irq Hbody Hhandler Hafter Hno_trigger)
    as (trace & Hmacro & Hobs & _).
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
      h (sys_ram sys) (mkHartMacroObservation outcome []) next (sys_ram sys)).
  { exact (scalar_source_interrupt_macro cfg irqs mtime bus h (sys_ram sys) irq
      Hbuffer Hwait Hselect). }
  assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys').
  { unfold sys'. eapply scalar_sail_board_source_macro_realizes_sys_steps
      with (observation := mkHartMacroObservation outcome []).
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - exact Hsingle.
    - exact Hhart0.
    - constructor.
    - exact Hsource. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys' next final).
  { constructor; [exact Hschedule | now exists false, trace | intros _; exact Hfinal]. }
  exists trace. split; [exact Hsource|]. split; [exact Hmacro|].
  split; [exact Hobs|]. now split.
Qed.
