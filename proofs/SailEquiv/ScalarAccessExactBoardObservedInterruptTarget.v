(** * Identify the typed interrupt and target in a supplied active Sail run *)
From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule ClockBridge
  HartStateEquiv IrqEquivUpdateFull IrqEquivSelect IrqEquivPriorityDispatch ScalarAccessBoardInterruptMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessExactBoardSampledDispatch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_active_observes_selected_interrupt
    ram_size sys h s step_no irq waiting final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
  let typed := ST.Step_Pending_Interrupt (sail_interrupt_of irq, target) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = Some irq ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting typed).
Proof.
  intros board mem handle target typed Hboundary Hwait Hselect Hactual.
  set (updated := sail_mip_before_callback s).
  set (sampled := sample_retirement_state updated).
  set (input := sail_board_macro_input ram_size sys step_no false).
  destruct (scalar_exact_board_sampled_dispatch ram_size sys h s step_no false Hboundary)
    as (t_irq & t_dispatch & Hirq & Hdispatch & _ & Hactive & _).
  assert (Hselected : select_pending_interrupt (hart_csr h) (hart_priv h)
    (input_hart_irqs input) (input_mtime input) = Some irq) by exact Hselect.
  change (sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) (option_map (fun chosen =>
      (sail_interrupt_of chosen, sail_target_of_source_irq (hart_csr h) (hart_priv h) chosen))
      (select_pending_interrupt (hart_csr h) (hart_priv h) (input_hart_irqs input) (input_mtime input)))
    (sampled, mem) t_dispatch) in Hdispatch.
  rewrite Hselected in Hdispatch.
  specialize (Hactive Hwait).
  assert (Hupdated : ST.register_lookup SailPostlude.sail_hart_state_reg updated = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (scalar_sail_run_hart_active_pending_interrupt board mem sampled step_no
     (sail_interrupt_of irq) target t_dispatch Hdispatch) as (t_active & Hbody).
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem updated mem sampled mem typed t_irq t_active
    Hirq Hupdated Hbody) as (prefix & Hcanonical).
  pose proof (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hwait) as Hstart.
  destruct (sail_macro_step_has_outcome_observation handle step_no false (fun _ => true)
    (ST.HART_ACTIVE tt) s mem waiting final final_mem trace Hactual Hstart)
    as (observation & Hinitial & observed & middle & before & after & Hprefix & Htrace & ->).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical) as (-> & _).
  split; [exact Hinitial|].
  exists typed, middle, before, after. exact (conj Hprefix (conj Htrace eq_refl)).
Qed.
