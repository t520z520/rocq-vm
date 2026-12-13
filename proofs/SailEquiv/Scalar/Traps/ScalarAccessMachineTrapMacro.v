(** * Machine delivery at the complete scalar-board macro boundary *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro PCBridge
  ClockBridge HartStateEquiv MachineRegisterEquiv BoundaryOutcomeAgreement
  EcallEbreakEquiv IrqEquivTrapBoundary IrqEquivTimerProfile SailScalarPhysicalBus
  ScalarAccessTrappedMacro ScalarAccessTrapHandler ScalarAccessMachineTrapState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_machine_trap_macro_agrees is_load bcfg step_no exit_wait h
    s mem s_irq mem_irq s_body mem_body page addr offset info ti tb :
  let handle := sail_scalar_physical_effects bcfg in
  let cs := hart_csr h in
  let code := scalar_fault_code is_load page in
  let ctx := scalar_fault_context is_load page addr offset in
  let htrap := apply_trap h false code addr in
  R_hart h s_body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_body))
    (MachineWord.N_to_word 1 1) = true ->
  (negb (bool_decide (hart_priv h = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  bv_bit (csr_mstatus cs) 39 = false ->
  bv_bit (csr_mstatus cs) 38 = false ->
  (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) ->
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
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = csr_mcause (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = csr_mepc (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = csr_mtval (hart_csr htrap) /\
    (hart_wait h = false ->
     Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
       ST.Machine = ('b"0") ->
     R_hart htrap final).
Proof.
  intros handle cs code ctx htrap Hrelation HS Hnondeleg HEPC Hsd H39 H38 Hmode
    Hirq Hactive Hbody Hafter Hno_trigger.
  destruct (scalar_exception_machine_agrees is_load bcfg mem_body h s_body page addr offset
    Hrelation HS Hnondeleg HEPC Hsd H39 H38 Hmode)
    as (s_handler & th & Hhandler & Hhandler_state & Hpriv & Hstatus & Hcause & Hepc & Hval).
  assert (Hframe : forall r,
    r <> sail_mcause_reg -> r <> sail_mstatus_reg -> r <> sail_mepc_reg ->
    r <> sail_mtval_reg -> r <> sail_mtval2_reg -> r <> sail_mtinst_reg -> r <> sail_priv_reg_eb ->
    ST.register_lookup r s_handler = ST.register_lookup r s_body).
  { intros r Hmc Hms Hme Hmt Hmt2 Hmi Hpr. rewrite Hhandler_state.
    now apply sync_write_state_frame. }
  assert (Hafter' : ST.register_lookup SailPostlude.sail_hart_state_reg s_handler = ST.HART_ACTIVE tt)
    by (rewrite Hframe by discriminate; exact Hafter).
  assert (Htrigger' : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_handler = None)
    by (rewrite Hframe by discriminate; exact Hno_trigger).
  destruct (scalar_trap_macro_from_exception_handler bcfg step_no exit_wait
    s mem s_irq mem_irq s_body mem_body s_handler _ ctx _ info (hart_pc htrap) ti tb th
    Hirq Hactive Hbody Hhandler Hafter' Htrigger')
    as (tr & Hmacro & Hpc & Hminstret & Houtcome).
  assert (Hlabel : sail_exception_outcome ctx = HTrap false code addr)
    by (destruct is_load, page; reflexivity).
  rewrite Hlabel in Houtcome.
  rewrite Hframe in Hminstret by discriminate.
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
    eapply (scalar_machine_trap_clock_R_hart h s_body s_handler code addr);
      try eassumption.
    unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite Hframe by discriminate.
    rewrite Hhandler_state, sync_write_state_priv.
    exact Hfilter.
Qed.
