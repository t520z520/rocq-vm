(** * Identify the compressed instruction fetched by an observed execution *)
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun ClockBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessActiveFetchForm
  ScalarAccessObservedDispatchPrefix.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_observed_compressed_execution_fetch_result
    bcfg step_no exit_wait tick (initial : ST.HartState)
    s mem irq waiting final final_mem trace execution info t_irq t_dispatch
    canonical_result canonical_fetched canonical_trace :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt
      (ST.register_lookup sail_priv_reg (sample_retirement_state irq)))
    (sample_retirement_state irq, mem) None (sample_retirement_state irq, mem) t_dispatch ->
  sail_macro_step handle step_no exit_wait tick s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no exit_wait initial s mem waiting trace
    (observe_sail_macro_outcome initial exit_wait waiting
      (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state irq, mem)
    canonical_result (canonical_fetched, mem) canonical_trace ->
  exists half,
    canonical_result = ST.F_RVC half /\
    ST.instr_info_instbits info = bv_zero_extend 32 half.
Proof.
  intros handle Hirq Hactive Hdispatch Hmacro Htyped Hcompressed Hcanonical.
  destruct (scalar_observed_active_run_step_eq bcfg step_no exit_wait tick
    initial s mem irq waiting final final_mem trace
    (ST.Step_Execute (execution, info)) t_irq Hirq Hactive Hmacro Htyped)
    as (active_observed & executed & t_active & Hselected & Hactive_run).
  subst active_observed.
  pose proof (sail_scalar_run_hart_active_fetch_form bcfg step_no
    (sample_retirement_state irq) mem canonical_fetched mem canonical_result
    t_dispatch canonical_trace executed t_active (ST.Step_Execute (execution, info))
    Hdispatch Hcanonical Hactive_run) as Hform.
  destruct Hform as [Hbase | Hcompressed_form].
  - destruct Hbase as (word & Hresult & Hnot_compressed & _).
    rewrite Hcompressed in Hnot_compressed. discriminate.
  - destruct Hcompressed_form as (half & Hresult & _ & Hbits).
    exists half. exact (conj Hresult Hbits).
Qed.
