(** * Supervisor delivery at the complete scalar-board macro boundary *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro PCBridge
  ClockBridge HartStateEquiv MachineRegisterEquiv BoundaryOutcomeAgreement
  IrqEquivTrapBoundary IrqEquivTimerProfile SailScalarPhysicalBus
  ScalarAccessTrappedMacro ScalarAccessTrapHandler ScalarAccessSupervisorTrap
  ScalarAccessSupervisorTrapState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_supervisor_trap_macro_agrees is_load bcfg step_no exit_wait h
    s mem s_irq mem_irq s_body mem_body page addr offset info ti tb :
  let handle := sail_scalar_physical_effects bcfg in
  let cs := hart_csr h in
  let code := scalar_fault_code is_load page in
  let ctx := scalar_fault_context is_load page addr offset in
  let htrap := apply_trap h false code addr in
  R_hart h s_body ->
  hart_priv h <> PrivM ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_body))
    (MachineWord.N_to_word 1 1) = true ->
  bv_bit (csr_medeleg cs) (Z.to_N code) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem_irq) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem_irq)
    (ST.Step_Execute (ST.Trap (sail_privilege_of (hart_priv h), ctx, sail_pc s_body), info))
    (s_body, mem_body) tb ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  exists final tr,
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem_body tr /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false tr (HTrap false code addr) /\
    sail_pc final = hart_pc htrap /\
    ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg s_body /\
    R_privilege htrap final /\
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) final = csr_mstatus (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.scause) final = csr_scause (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.sepc) final = csr_sepc (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.stval) final = csr_stval (hart_csr htrap) /\
    (hart_wait h = false ->
     Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
       ST.Supervisor = ('b"0") ->
     R_hart htrap final).
Proof.
  intros handle cs code ctx htrap Hrelation Hnotm HS Hdeleg HEPC Hsd Hmode
    Hirq Hactive Hbody Hafter Hno_trigger.
  destruct (scalar_exception_supervisor_agrees is_load bcfg mem_body h s_body page addr offset
    Hrelation Hnotm HS Hdeleg HEPC Hsd Hmode)
    as (s_handler & th & Hhandler & Hhandler_state & Hpriv & Hstatus & Hcause & Hepc & Hval).
  assert (Hafter' : ST.register_lookup SailPostlude.sail_hart_state_reg s_handler = ST.HART_ACTIVE tt).
  { rewrite Hhandler_state, supervisor_sync_store_state_frame by discriminate. exact Hafter. }
  assert (Htrigger' : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_handler = None).
  { rewrite Hhandler_state, supervisor_sync_store_state_frame by discriminate. exact Hno_trigger. }
  assert (Hhandler_minstret : ST.register_lookup sail_minstret_reg s_handler =
    ST.register_lookup sail_minstret_reg s_body).
  { rewrite Hhandler_state, supervisor_sync_store_state_frame by discriminate. reflexivity. }
  destruct (scalar_trap_macro_from_exception_handler bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_handler _ ctx _ info (hart_pc htrap) ti tb th
    Hirq Hactive Hbody Hhandler Hafter' Htrigger')
    as (tr & Hmacro & Hpc & Hminstret & Houtcome).
  assert (Hlabel : sail_exception_outcome ctx = HTrap false code addr)
    by (destruct is_load, page; reflexivity).
  rewrite Hlabel in Houtcome.
  rewrite Hhandler_minstret in Hminstret.
  set (final := tick_clock_state
    (interrupt_try_step_state (put_sail_nextpc s_handler (hart_pc htrap)))) in *.
  pose proof (fun r => scalar_trap_macro_lookup_other r s_handler (hart_pc htrap)) as Hclock_frame.
  fold final in Hclock_frame.
  exists final, tr. repeat match goal with |- _ /\ _ => split end; try assumption.
  - unfold R_privilege in *. rewrite Hclock_frame by reflexivity. exact Hpriv.
  - rewrite Hclock_frame by reflexivity. exact Hstatus.
  - rewrite Hclock_frame by reflexivity. exact Hcause.
  - rewrite Hclock_frame by reflexivity. exact Hepc.
  - rewrite Hclock_frame by reflexivity. exact Hval.
  - intros Hwait Hfilter. unfold final.
    eapply (scalar_supervisor_trap_clock_R_hart h s_body s_handler code addr);
      try eassumption.
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    assert (Hcfg : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_handler =
        ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body).
    { rewrite Hhandler_state, supervisor_sync_store_state_frame by discriminate. reflexivity. }
    assert (Hpriv_handler : ST.register_lookup sail_priv_reg s_handler = ST.Supervisor).
    { rewrite Hhandler_state. unfold supervisor_sync_store_state, sail_priv_reg.
      cbn beta zeta. apply register_lookup_set_same. }
    now rewrite Hcfg, Hpriv_handler.
Qed.
