(** * Pair a checked source fetch failure with the actual Sail trap macro *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  SeqMacro SeqMacroOutcome StoreBuffer BoundaryOutcomeAgreement IrqEquivTrapBoundary
  ScalarAccessBoardLowFetchFault ScalarAccessBoardFetchTrap IrqEquivActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fetch_fault_macro_from_runs `{FloatOps} board cfg irqs mtime h
    s s_irq fetched handler_regs rom ram step_no exit_wait txns exc fva tlb1
    context irq_trace dispatch_trace fetch_trace handler_trace reentrant reenter_trace :
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state s_irq in
  let outcome := HTrap false (exception_code exc) fva in
  let htrap := apply_trap (set_tlb h tlb1) false (exception_code exc) fva in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchFault exc fva tlb1) ->
  bus_txns_step bus txns ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) dispatch_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error context) (fetched, mem) fetch_trace ->
  sail_exception_outcome context = outcome ->
  sail_run handle (Sail.handle_exception context) (fetched, mem) tt
    (handler_regs, mem) handler_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg handler_regs = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler_regs = None ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (interrupt_try_step_state handler_regs)) mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace outcome.
Proof.
  intros handle mem bus sampled outcome htrap Hempty Hwait Hnone Hsource_fetch Hbus
    Hirq Hactive Hdispatch Hreenter Hfetch Houtcome Hhandler Hhandler_active Htrigger.
  destruct (sail_scalar_run_hart_active_fetch_fault board mem sampled fetched step_no context
    reentrant dispatch_trace reenter_trace fetch_trace Hdispatch Hreenter Hfetch)
    as (active_trace & Hactive_run).
  destruct (sail_scalar_fetch_trap_macro_from_handler board step_no exit_wait s mem s_irq fetched
    handler_regs context irq_trace active_trace handler_trace outcome Hirq Hactive Hactive_run
    Hhandler Hhandler_active Htrigger Houtcome) as (trace & Hmacro & Hobs & _).
  exists trace. split; [|now split].
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  rewrite <- (set_sbuf_nil_of_empty htrap Htrap_empty) at 1.
  replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
    by now rewrite Htrap_empty, app_nil_r.
  eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
  - exact Hempty.
  - apply LabeledBoundaryBus. eapply StepUsing_FetchFault; eassumption.
  - exact Hbus.
  - rewrite Htrap_empty. constructor.
Qed.
