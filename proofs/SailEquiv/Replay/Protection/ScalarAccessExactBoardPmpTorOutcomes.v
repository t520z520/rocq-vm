(** * Architectural outcome labels from the generated TOR setup rounds *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge
  BoundaryOutcomeAgreement BareFetch CsrComposition ActiveOpImm
  IrqEquivTimerProfile MachineRegisterEquiv TrapEquivEntry TrapEquivSupervisor ScalarAccessPrivPmpDenied
  ScalarAccessOrdinaryTrapHandler ScalarAccessUpdateMipRegisterFrame
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessBoardExactPmaObservedXret ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardAlignedPhaseWitnesses.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_tor_retired_observation i s mem waiting trace info :
  input_exit_wait i = false ->
  sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
    s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace HRetired.
Proof.
  intros Hexit Htyped. rewrite Hexit in Htyped |- *.
  exact (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s mem waiting trace info Htyped).
Qed.

Lemma scalar_tor_upper_retires i s mem waiting final final_mem trace :
  scalar_exact_board_observed_upper_input i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace HRetired.
Proof.
  intros (Hexit & _ & Hadmit) Hrun.
  destruct (Hadmit _ _ _ _ Hrun) as (info & Htyped & _).
  exact (scalar_tor_retired_observation _ _ _ _ _ _ Hexit Htyped).
Qed.

Lemma scalar_tor_csr_retires i s mem addr operand rd immediate op waiting final final_mem trace :
  input_exit_wait i = false ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem addr operand rd immediate op ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace HRetired.
Proof.
  intros Hexit Hphase Hrun.
  destruct (scalar_exact_board_csr_phases_supply_observation _ _ _ _ _ _ _ _ _ Hphase)
    as (_ & Hadmit).
  destruct (Hadmit _ _ _ _ Hrun) as (info & Htyped & _).
  exact (scalar_tor_retired_observation _ _ _ _ _ _ Hexit Htyped).
Qed.

Lemma scalar_tor_xret_retires i s mem waiting final final_mem trace :
  scalar_exact_board_observed_xret_input i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace HRetired.
Proof.
  intros (Hexit & _ & Hadmit) Hrun.
  destruct (Hadmit _ _ _ _ Hrun) as (info & sret & Htyped & _).
  exact (scalar_tor_retired_observation _ _ _ _ _ _ Hexit Htyped).
Qed.

Lemma scalar_tor_denial_observes_fetched_word i s rom ram word waiting final final_mem trace :
  let mem := mkSailPhysicalMemory rom ram in
  input_tick i = (fun _ => true) ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = word ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace (HTrap false (exception_code ExcIllegalInstr) (zext64 word)).
Proof.
  intros mem Htick Halign Hword
    (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate & op
      & reentrant & ti & td & tr & tf & dest & Htarget & HS & Hinitial & Hupdate
      & Htrigger & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec) Hrun.
  set (sampled := sample_retirement_state s_irq) in *.
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
    sail_pc_reg HS eq_refl eq_refl Hupdate) as Hpc.
  change (sail_pc sampled = sail_pc s) in Hpc.
  assert (Hsampled_priv : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate).
    exact Hpriv. }
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000 cs pm
    s mem s_irq ti ram HS Hupdate Hdomain) as Hsampled_domain.
  change (scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm sampled ram) in Hsampled_domain.
  destruct Hsampled_domain as (Hsize & Hrel & Hlegal & Hpaging & Hbare & Htable & Hhtif & Hpart).
  destruct Hpart as [(Halign4 & Hbase & Hrange & Hpmp) | (Halign2 & _)].
  2: rewrite Hpc, Halign in Halign2; discriminate.
  destruct (sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_run 0x80000000 cs pm sampled rom ram
    Hsize Hrel Hlegal ltac:(destruct pm; exact Hsampled_priv)
    Hpaging Hbare Halign4 Hbase Hrange Hpmp Htable Hhtif) as (tw & Hexpected & _).
  rewrite Hpc, Hword in Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hexpected) as (Hraw & _ & _).
  injection Hraw as Hraw.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
    exact Hinitial. }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate).
    exact Htrigger. }
  destruct (sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti td tr tf dest Htick Htarget HS Hupdate Hactive_irq Htrigger_irq
    Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & _).
  set (info := active_base_instruction_info sampled
    (scalar_priv_pmp_word target operand rd immediate op)
    (scalar_priv_pmp_insn target operand rd immediate op) reentrant).
  set (step := ST.Step_Execute (ST.Illegal_Instruction tt, info)).
  pose proof (ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation
    board i s mem s_irq _ _ step waiting final final_mem ti tb trace Hinitial Hupdate Hactive_irq Hbody Hrun)
    as Htyped.
  unfold sail_macro_observes_hart_outcome.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hinitial.
  rewrite Hinitial.
  exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting step).
  split; [exact Htyped|].
  assert (Hbits : ST.instr_info_instbits info = word).
  { change (bv_zero_extend 32 (scalar_priv_pmp_word target operand rd immediate op) = word).
    rewrite bv_zero_extend_idemp. exact Hraw. }
  change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) =
    Some (HTrap false (exception_code ExcIllegalInstr) (zext64 word))).
  rewrite Hbits, scalar_illegal_instr_exception_context.
  exact (f_equal (@Some HartOutcome)
    (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt)
      (zext64 word) ScalarIllegalInstr)).
Qed.

Lemma scalar_tor_denied_probe_tval :
  zext64 (scalar_priv_pmp_word (PrivPmpCfg false) (Z_to_bv 5 0) (Z_to_bv 5 0)
    false ST.CSRRS) = Z_to_bv 64 0x3a002073.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
