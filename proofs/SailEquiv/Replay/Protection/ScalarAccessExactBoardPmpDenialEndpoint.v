(** * Construct the exact clocked endpoint of an ordinary privilege-denied PMP access *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge ActiveOpImm
  MachineRegisterEquiv IrqEquivTimerProfile IrqEquivTrapBoundary TrapEquivEntry TryStepIllegal TrapEquivSupervisor
  ScalarAccessPrivPmpDenied ScalarAccessRetiredMacro ScalarAccessPmpcfgFetchRegisterFrame
  ScalarAccessUpdateMipRegisterFrame ScalarAccessOrdinaryIllegalSlot16Trace ScalarAccessOrdinaryIllegalEndpoint ScalarAccessOrdinaryIllegalCounter
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_privilege_denied_pmp_executes_to_selected_trap_vector i s mem :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  exists trapped trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false trapped mem trace /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg s /\
    exists pm,
      let cause := exception_code ExcIllegalInstr in
      let delegation := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
      let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit delegation (Z.to_N cause))%bool in
      let vector := if delegated then ST.register_lookup sail_stvec_reg s
        else ST.register_lookup sail_mtvec_reg s in
      ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
      Sail.tvec_addr vector (Z_to_bv 64 cause) = Some (sail_pc trapped).
Proof.
  destruct mem as [rom ram].
  intros Htick (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate & op
    & reentrant & ti & td & tr & tf & dest & Htarget & HS & Hactive & Hupdate & Htrigger
    & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  set (sampled := sample_retirement_state s_irq) in *.
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  set (info := active_base_instruction_info sampled
    (scalar_priv_pmp_word target operand rd immediate op)
    (scalar_priv_pmp_insn target operand rd immediate op) reentrant).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (cause := exception_code ExcIllegalInstr) in *.
  set (med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) in *.
  set (delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool) in *.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) Hactive). }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate) Htrigger). }
  destruct (sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti td tr tf dest Htick Htarget HS Hupdate Hactive_irq Htrigger_irq
    Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & _).
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate). }
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = sail_privilege_of pm).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti HS Hupdate).
    exact Hpriv. }
  assert (Hmed_execution : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution = med).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_64 ST.medeleg) HS eq_refl eq_refl Hupdate). }
  assert (Hvec_execution : Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg execution
     else ST.register_lookup sail_mtvec_reg execution) (Z_to_bv 64 cause) = Some dest).
  { destruct delegated; unfold execution, put_sail_nextpc, sampled;
      rewrite register_lookup_set_other by reflexivity.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_stvec_reg HS eq_refl eq_refl Hupdate). exact Hvec.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  assert (Hactive_execution : ST.register_lookup SailPostlude.sail_hart_state_reg execution = ST.HART_ACTIVE tt).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Htrigger_execution : ST.register_lookup SailPostlude.sail_written_trigger_index_reg execution = None).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem execution pm info dest
    Hpriv_execution HS_execution ltac:(cbn zeta; rewrite Hmed_execution; exact Hvec_execution)
    Hactive_execution Htrigger_execution) as (trapped & th & Hhandler & _ & Hafter & Hno_trigger).
  pose proof (sail_scalar_illegal_handler_nextpc board mem execution pm info dest trapped th
    Hpriv_execution HS_execution ltac:(cbn zeta; rewrite Hmed_execution; exact Hvec_execution)
    Hhandler) as Hnext.
  pose proof (sail_scalar_illegal_handler_preserves_minstret board mem execution pm info dest trapped th
    Hpriv_execution HS_execution ltac:(cbn zeta; rewrite Hmed_execution; exact Hvec_execution)
    Hhandler) as Hhandler_count.
  assert (Hexecution_count : ST.register_lookup sail_minstret_reg execution =
      ST.register_lookup sail_minstret_reg s).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_minstret_reg HS eq_refl eq_refl Hupdate). }
  apply (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _))
    in Hupdate, Hbody, Hhandler.
  destruct (sail_macro_illegal_from_handler handle (input_step_no i) (input_exit_wait i)
    s mem s_irq mem execution mem trapped mem (ST.HART_ACTIVE tt) info ti tb th
    Hupdate Hactive_irq Hbody Hhandler Hafter Hno_trigger) as (trace & Hrun).
  rewrite Htick.
  set (final := tick_clock_state (interrupt_try_step_state trapped)) in Hrun.
  exists final, trace. split.
  - exact (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler
      board bool (sail_macro_program (input_step_no i) (input_exit_wait i) (fun _ => true))
      (s, mem) false (final, mem) trace) Hrun).
  - destruct (sail_macro_active_illegal_handler_endpoint handle (input_step_no i) (input_exit_wait i)
      s mem s_irq mem execution mem trapped mem info ti tb th false final mem trace
      Hupdate Hactive_irq Hbody Hhandler Hafter Hno_trigger Hrun) as (_ & _ & Hpc & Hclock_count).
    split.
    { exact (eq_trans Hclock_count (eq_trans Hhandler_count Hexecution_count)). }
    exists pm. split; [exact Hpriv|]. now rewrite Hpc, Hnext.
Qed.

Theorem scalar_exact_board_privilege_denied_pmp_executes_to_trap i s mem :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  exists trapped trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false trapped mem trace.
Proof.
  intros Htick Hphases.
  destruct (scalar_exact_board_privilege_denied_pmp_executes_to_selected_trap_vector i s mem Htick Hphases)
    as (trapped & trace & Hrun & _).
  now exists trapped, trace.
Qed.
