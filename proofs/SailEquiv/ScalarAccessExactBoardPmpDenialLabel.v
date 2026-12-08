(** * The actual label of a bare PMP denial contains the exact RAM instruction *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge BareFetch ActiveOpImm
  HartStateEquiv MachineRegisterEquiv BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessPrivPmpDenied
  ScalarAccessOrdinaryTrapHandler ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardBareFetchWord ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPmpCsrObservedPhases ScalarAccessExactBoardPmpDenialFullCsrs.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Notation handle := ScalarAccessExactBoardPmpDenialFullCsrs.handle.

Theorem scalar_exact_board_privilege_denied_pmp_actual_label
    i s mem waiting final final_mem trace :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace (HTrap false (exception_code ExcIllegalInstr)
      (zext64 (ram_word32 (sail_main_ram mem) (sail_pc s)))).
Proof.
  destruct mem as [rom ram].
  intros Htick (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate & op
    & reentrant & ti & td & tr & tf & dest & Htarget & HS & Hactive & Hupdate & Htrigger
    & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec) Hrun.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (sampled := sample_retirement_state s_irq) in *.
  set (raw := scalar_priv_pmp_word target operand rd immediate op).
  set (info := active_base_instruction_info sampled raw
    (scalar_priv_pmp_insn target operand rd immediate op) reentrant).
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
  assert (Hsampled_pc : sail_pc sampled = sail_pc s).
  { exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_pc_reg HS eq_refl eq_refl Hupdate). }
  assert (Hsampled_priv : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate) Hpriv). }
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000 cs pm
    s mem s_irq ti ram HS Hupdate Hdomain) as Hsampled_domain.
  change (scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm sampled ram) in Hsampled_domain.
  destruct (sail_scalar_exact_board_bare_fetch_actual_word 0x80000000 cs pm sampled rom ram
    _ _ tf ltac:(destruct pm; exact Hsampled_priv) Hsampled_domain Hfetch)
    as (Hraw & _ & _).
  rewrite Hsampled_pc in Hraw.
  change (ST.F_Base raw = ST.F_Base (ram_word32 ram (sail_pc s))) in Hraw.
  pose proof (f_equal (fun fetched => match fetched with ST.F_Base word => word
                                     | _ => Z_to_bv 32 0 end) Hraw) as Hword.
  change (raw = ram_word32 ram (sail_pc s)) in Hword.
  pose proof (ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation
    board i s mem s_irq _ _ (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    waiting final final_mem ti tb trace Hactive Hupdate Hactive_irq Hbody Hrun) as Hobs.
  assert (Hbits : ST.instr_info_instbits info = raw).
  { change (bv_zero_extend 32 raw = raw). apply bv_zero_extend_idemp. }
  unfold sail_macro_observes_hart_outcome.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
  rewrite Hactive.
  eexists. split; [exact Hobs|].
  change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) =
    Some (HTrap false (exception_code ExcIllegalInstr)
      (zext64 (ram_word32 ram (sail_pc s))))).
  f_equal. rewrite Hbits, scalar_illegal_instr_exception_context, Hword.
  exact (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt)
    (zext64 (ram_word32 ram (sail_pc s))) ScalarIllegalInstr).
Qed.


Corollary scalar_exact_board_privilege_denied_pmp_label_unique
    i s mem waiting final final_mem trace outcome :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s mem waiting trace outcome ->
  outcome = HTrap false (exception_code ExcIllegalInstr)
    (zext64 (ram_word32 (sail_main_ram mem) (sail_pc s))).
Proof.
  intros Htick Hphases Hrun Houtcome.
  exact (sail_macro_hart_outcome_unique handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem waiting final final_mem trace outcome _ Hrun Houtcome
    (scalar_exact_board_privilege_denied_pmp_actual_label
      i s mem waiting final final_mem trace Htick Hphases Hrun)).
Qed.

Corollary scalar_exact_board_replayed_pmp_denial_has_exact_source_label
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) sectors
    i sys h s waiting sysf hf final final_mem trace observation :
  let mem := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  scalar_exact_board_ram_outcome_round initial_ram disk sectors
    i sys h s waiting sysf hf final trace observation ->
  macro_boundary_outcome observation = HTrap false (exception_code ExcIllegalInstr)
    (zext64 (ram_word32 (sys_ram sys) (hart_pc h))).
Proof.
  intros mem Hboundary Htick Hphases Hrun [_ Hobs _ _ _].
  pose proof (R_hart_pc _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpc.
  change (hart_pc h = sail_pc s) in Hpc.
  rewrite Hpc.
  exact (scalar_exact_board_privilege_denied_pmp_label_unique
    i s mem waiting final final_mem trace (macro_boundary_outcome observation)
    Htick Hphases Hrun Hobs).
Qed.
