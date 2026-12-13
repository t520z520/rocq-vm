(** * Paired scalar LOAD access-fault macro *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge
  PCBridge StoreBuffer IrqEquivActive IrqEquivTrapBoundary ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

(** Source LOAD faults preserve the empty store buffer while consuming the
    exact fetch and data transaction traces. *)
Theorem scalar_source_load_fault_macro `{FloatOps}
    cfg translate irqs mtime h (ram ram_final : RamState) (bus : BusSlaveRel RamState)
    w (imm : mword 12) signed (rs1 rd : reg_id) raw tlb1 ic1 tlb2
    (fetch_bus data_bus : list BusTxn) exc fva :
  let h1 := set_icache (set_tlb h tlb2) ic1 in
  let htrap := apply_trap h1 false (exception_code exc) fva in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs1 (sext64 imm))) tlb1 ic1) ->
  load_scalar_using translate cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
    (bv_add (read_xreg h rs1) (sext64 imm)) w
    data_bus
    (LoadFault exc fva tlb2) ->
  bus_txns_step bus (fetch_bus ++ data_bus) ram ram_final ->
  hart_labeled_macro_step translate cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false (exception_code exc) fva) (fetch_bus ++ data_bus))
    htrap ram_final.
Proof.
  intros h1 htrap Hempty Hwait Hpending Hfetch Hload Hbus.
  set (trap_outcome := HTrap false (exception_code exc) fva).
  assert (Hsource_step : hart_step_using translate (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (trap_outcome, HBus (fetch_bus ++ data_bus)) htrap).
  { unfold trap_outcome, htrap, h1.
    eapply StepUsing_LoadFault; eassumption. }
  assert (Hsource_action : hart_labeled_boundary_action translate cfg irqs mtime
      h trap_outcome (HBus (fetch_bus ++ data_bus)) htrap).
  { econstructor. exact Hsource_step. }
  assert (Hsource_macro : hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation trap_outcome
        (fetch_bus ++ data_bus)) htrap ram_final).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
    pose proof (set_sbuf_nil_of_empty htrap Htrap_empty) as Hfinal.
    rewrite <- Hfinal at 1.
    replace (fetch_bus ++ data_bus) with ((fetch_bus ++ data_bus) ++
      map drain_txn (hart_sbuf htrap)) at 1 by (rewrite Htrap_empty, app_nil_r; reflexivity).
    eapply LabeledMacro with (event := HBus (fetch_bus ++ data_bus))
      (h1 := htrap) (b1 := ram_final).
    - exact Hempty.
    - exact Hsource_action.
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  exact Hsource_macro.
Qed.

(** Pair the source operation with the actual generated exception postlude. *)
Theorem scalar_load_trap_macro_from_runs `{FloatOps}
    bcfg cfg translate irqs mtime h ram ram_final rom
    s s_irq mem mem_irq s_body mem_body s_ctx mem_ctx s_handler mem_handler s_trap mem_trap
    step_no exit_wait w (imm : mword 12) signed (rs1 rd : reg_id) raw tlb1 ic1 tlb2
    (fetch_bus data_bus : list BusTxn)
    exc fva priv ctx pc info ctx' dest t_irq t_body t_ctx t_handler t_pc :
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let h1 := set_icache (set_tlb h tlb2) ic1 in
  let htrap := apply_trap h1 false (exception_code exc) fva in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs1 (sext64 imm))) tlb1 ic1) ->
  load_scalar_using translate cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
    (bv_add (read_xreg h rs1) (sext64 imm)) w
    data_bus
    (LoadFault exc fva tlb2) ->
  bus_txns_step bus (fetch_bus ++ data_bus) ram ram_final ->
  mem = mkSailPhysicalMemory rom ram ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.update_mip tt)
    (s, mem) tt (s_irq, mem_irq) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem_irq)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), info)) (s_body, mem_body) t_body ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.transform_exception_context ctx info)
    (s_body, mem_body) ctx' (s_ctx, mem_ctx) t_ctx ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.exception_handler priv ctx' pc)
    (s_ctx, mem_ctx) dest (s_handler, mem_handler) t_handler ->
  sail_run (sail_scalar_physical_effects bcfg) (Sail.set_next_pc dest)
    (s_handler, mem_handler) tt (s_trap, mem_trap) t_pc ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) fva ->
  sail_main_ram mem_trap = ram_final ->
  exists tr,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code exc) fva)
        (fetch_bus ++ data_bus))
      htrap ram_final /\
    sail_macro_step (sail_scalar_physical_effects bcfg) step_no exit_wait (fun _ => true)
      s mem false (tick_clock_state (interrupt_try_step_state s_trap)) mem_trap tr /\
    sail_pc (tick_clock_state (interrupt_try_step_state s_trap)) = sail_nextpc s_trap /\
    ST.register_lookup sail_minstret_reg
      (tick_clock_state (interrupt_try_step_state s_trap)) =
      ST.register_lookup sail_minstret_reg s_trap /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects bcfg)
      step_no exit_wait s mem false tr (HTrap false (exception_code exc) fva) /\
    sail_main_ram mem_trap = ram_final.
Proof.
  intros bus h1 htrap Hempty Hwait Hpending Hfetch Hload Hbus Hmem
    Hirq Hactive Hbody Hctx Hhandler Hpc Hafter Hno_trigger Houtcome Hram.
  pose proof (scalar_source_load_fault_macro cfg translate irqs mtime h ram ram_final
    bus w imm signed rs1 rd raw tlb1 ic1 tlb2 fetch_bus data_bus exc fva
    Hempty Hwait Hpending Hfetch Hload Hbus) as Hsource_macro.
  destruct (scalar_trap_macro_observed_from_runs bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_ctx mem_ctx s_handler mem_handler s_trap mem_trap
    priv ctx pc info ctx' dest t_irq t_body t_ctx t_handler t_pc
    Hirq Hactive Hbody Hctx Hhandler Hpc Hafter Hno_trigger)
    as (tr & Hmacro & Hpc_final & Hminstret & Hlabel).
  rewrite Houtcome in Hlabel.
  exists tr. repeat split; assumption.
Qed.
