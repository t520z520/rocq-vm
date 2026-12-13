(** * Relating the architectural state at a paired fetch trap boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivTrapBoundary
  ScalarAccessBoardFetchFaultMacro ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fetch_fault_macro_related `{FloatOps} board cfg irqs mtime h
    s s_irq fetched rom ram step_no exit_wait txns exc exception fva tlb1
    irq_trace dispatch_trace fetch_trace reentrant reenter_trace :
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state s_irq in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let htrap := apply_trap (set_tlb h tlb1) false code fva in
  let cs := hart_csr h in
  let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  scalar_address_exception exc exception ->
  R_hart (set_tlb h tlb1) fetched ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchFault exc fva tlb1) ->
  bus_txns_step bus txns ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) dispatch_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) (fetched, mem) fetch_trace ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa fetched))
    (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) fetched)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace outcome /\
    R_hart htrap final.
Proof.
  intros handle mem bus sampled code ctx outcome htrap cs delegated vec target_priv Hkind Hrelated
    Hempty Hwait Hnone Hsource Hbus Hirq Hactive Hdispatch Hreenter Hfetch HS HEPC Hsd Hmachine
    Hvec Hclock.
  destruct (scalar_address_exception_postlude_agrees board mem (set_tlb h tlb1) fetched
    exc exception fva Hkind Hrelated Hwait HS HEPC Hsd Hmachine Hvec Hclock)
    as (handler & th & Hhandler & _ & Hhandler_active & Htrigger & Hfinal).
  destruct (scalar_fetch_fault_macro_from_runs board cfg irqs mtime h s s_irq fetched handler
    rom ram step_no exit_wait txns exc fva tlb1 ctx irq_trace dispatch_trace fetch_trace th
    reentrant reenter_trace Hempty Hwait Hnone Hsource Hbus Hirq Hactive Hdispatch Hreenter Hfetch
    (scalar_address_exception_outcome exc exception fva Hkind) Hhandler Hhandler_active Htrigger)
    as (trace & Hsource_macro & Hmacro & Houtcome).
  exists (tick_clock_state (interrupt_try_step_state handler)), trace.
  split; [exact Hsource_macro|]. split; [exact Hmacro|]. now split.
Qed.
