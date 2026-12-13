(** * Dispatch the matching scalar exception to its architectural target *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile SailScalarPhysicalBus ScalarAccessTrapHandler
  ScalarAccessMachineTrapMacro ScalarAccessSupervisorTrapMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_routed_trap_macro_agrees is_load bcfg step_no exit_wait h
    s mem s_irq mem_irq s_body mem_body page addr offset info ti tb :
  let handle := sail_scalar_physical_effects bcfg in
  let cs := hart_csr h in
  let code := scalar_fault_code is_load page in
  let ctx := scalar_fault_context is_load page addr offset in
  let htrap := apply_trap h false code addr in
  let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_hart h s_body ->
  hart_wait h = false ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_body))
    (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem_irq)
    (ST.Step_Execute (ST.Trap (sail_privilege_of (hart_priv h), ctx, sail_pc s_body), info))
    (s_body, mem_body) tb ->
  exists final trace,
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem_body trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace (HTrap false code addr) /\
    sail_pc final = hart_pc htrap /\
    ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg s_body /\
    R_privilege htrap final /\
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) final = csr_mstatus (hart_csr htrap) /\
    ((if delegated then
        Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
          ST.Supervisor = ('b"0")
      else Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
          ST.Machine = ('b"0")) ->
      R_hart htrap final).
Proof.
  intros handle cs code ctx htrap delegated vec Hrelated Hwait HS HEPC Hsd Hmachine Hvec
    Hirq Hactive Hbody.
  pose proof (R_hart_active _ _ Hrelated Hwait) as Hafter.
  pose proof (R_hart_no_trigger_index _ _ Hrelated) as Htrigger.
  unfold vec in Hvec. destruct delegated eqn:Hdeleg.
  - unfold delegated in Hdeleg. apply andb_true_iff in Hdeleg as [Hnotm Hbit].
    apply negb_true_iff in Hnotm. apply bool_decide_eq_false_1 in Hnotm.
    destruct (scalar_supervisor_trap_macro_agrees is_load bcfg step_no exit_wait h s mem s_irq mem_irq
      s_body mem_body page addr offset info ti tb Hrelated Hnotm HS Hbit HEPC Hsd Hvec
      Hirq Hactive Hbody Hafter Htrigger) as (final & trace & Hmacro & Hlabel & Hpc & Hir & Hpriv & Hms
        & _ & _ & _ & Hfull).
    exists final, trace. repeat match goal with |- _ /\ _ => split end; try assumption.
    exact (Hfull Hwait).
  - destruct (Hmachine eq_refl) as [H39 H38].
    destruct (scalar_machine_trap_macro_agrees is_load bcfg step_no exit_wait h s mem s_irq mem_irq
      s_body mem_body page addr offset info ti tb Hrelated HS Hdeleg HEPC Hsd H39 H38 Hvec
      Hirq Hactive Hbody Hafter Htrigger) as (final & trace & Hmacro & Hlabel & Hpc & Hir & Hpriv & Hms
        & _ & _ & _ & Hfull).
    exists final, trace. repeat match goal with |- _ /\ _ => split end; try assumption.
    exact (Hfull Hwait).
Qed.
