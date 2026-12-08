(** * Exact-board clocked trace safety for an unimplemented PMP CSR *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge ActiveOpImm
  CsrComposition CsrEquiv_DecodeMscratch MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry
  EcallEbreakEquiv IrqEquivTrapBoundary TryStepIllegal
  ScalarAccessBoardExactPma ScalarAccessOrdinaryTrapHandler ScalarAccessRetiredMacro
  ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessUpdateMipRegisterFrame ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessUpdateMipSlot16Trace ScalarAccessPendingSetSlot16Trace
  ScalarAccessUnimplementedPmpDenied ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessMachineExceptionSlot16Trace ScalarAccessPmpDeniedActiveSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_certify_exact_board_unimplemented_pmp_machine_round_from_phases_with_active
    ram_size cs rom ram i s s_irq fetched fetched_mem target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  scalar_unimplemented_pmp_target target ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (scalar_unimplemented_pmp_word target operand rd immediate op))
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
    Some dest ->
  (exists trace, sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info sampled
        (scalar_unimplemented_pmp_word target operand rd immediate op)
        (scalar_unimplemented_pmp_insn target operand rd immediate op) reentrant))
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4), mem) trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled Htick Htarget HS Hupdate Hactive Htrigger Hpriv
    Hdispatch Hreenter Hfetch Hdomain Help Hvec.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate)
    as HS_sampled.
  pose proof (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti
    HS Hupdate) as Hsampled_priv.
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { unfold sampled. rewrite Hsampled_priv. exact Hpriv. }
  pose proof (scalar_exact_board_ram_fetch_domain_after_update_mip
    ram_size cs s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  destruct (sail_scalar_exact_board_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs sampled rom ram _ (fetched, fetched_mem) t_fetch Hpriv_sampled Hsample_domain Hfetch)
    as (Hframe & Hsafe_fetch).
  injection Hframe as Hfetched Hfetched_mem. subst fetched fetched_mem.
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled. rewrite (sail_scalar_sample_after_update_mip_register_frame
      board s mem s_irq ti (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate). exact Help. }
  pose proof (sail_scalar_dispatch_machine_slot16_safe_trace board sampled mem _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  set (raw := scalar_unimplemented_pmp_word target operand rd immediate op).
  set (instruction := scalar_unimplemented_pmp_insn target operand rd immediate op).
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = ST.Machine).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hdenied : forall access, Sail.check_CSR_result (scalar_unimplemented_pmp_addr target)
      (ST.register_lookup sail_priv_reg execution) access = ST.returnM (ST.CSR_Illegal tt)).
  { rewrite Hpriv_execution. intros access.
    exact (sail_unimplemented_pmp_check_denied target PrivM access Htarget). }
  destruct (sail_scalar_csr_denied_active_slot16_safe_run board (input_step_no i) sampled mem
    sampled mem (scalar_unimplemented_pmp_addr target) operand rd immediate op
    reentrant t_dispatch t_reenter t_fetch Hdispatch Hsafe_dispatch Hreenter Hfetch
    Hsafe_fetch Help_sampled Hdenied) as (t_active & Hbody & Hsafe_body).
  split; [now exists t_active|].
  set (info := active_base_instruction_info sampled raw instruction reentrant) in *.
  set (addr := zext64 raw).
  assert (Hinfo : ST.instr_info_instbits info = raw).
  { change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hvec_execution : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg execution)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some dest).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  destruct (sail_scalar_handle_address_exception_machine_slot16_safe_run board mem execution PrivM
    (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution)
    ExcIllegalInstr (ST.E_Illegal_Instr tt) addr dest ScalarIllegalInstr Hpriv_execution
    HS_execution eq_refl eq_refl Hvec_execution) as (t_handler & Hhandler & Hsafe_handler).
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) =
      scalar_address_exception_context (ST.E_Illegal_Instr tt) addr).
  { rewrite Hinfo. apply scalar_illegal_instr_exception_context. }
  rewrite <- Hcontext in Hhandler.
  set (trapped := put_sail_nextpc
    (sync_write_state execution (sail_pc execution) (Z_to_bv 6 (exception_code ExcIllegalInstr)) addr)
    dest) in *.
  assert (Htrapped_frame : forall r,
      ST.register_beq r sail_nextpc_reg = false ->
      r <> sail_mcause_reg -> r <> sail_mstatus_reg -> r <> sail_mepc_reg ->
      r <> sail_mtval_reg -> r <> sail_mtval2_reg -> r <> sail_mtinst_reg ->
      r <> sail_priv_reg_eb -> ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_lookup r trapped = ST.register_lookup r s_irq).
  { intros r Hnext Hcause Hstatus Hepc Hval Hval2 Hinst Hpriv_r Hinc.
    unfold trapped, put_sail_nextpc at 1.
    rewrite register_lookup_set_other by exact Hnext.
    rewrite sync_write_state_frame by assumption.
    unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by assumption.
    reflexivity. }
  assert (Hactive_trap : ST.register_lookup SailPostlude.sail_hart_state_reg trapped = ST.HART_ACTIVE tt).
  { rewrite Htrapped_frame by (reflexivity || discriminate). exact Hactive. }
  assert (Htrigger_trap : ST.register_lookup SailPostlude.sail_written_trigger_index_reg trapped = None).
  { rewrite Htrapped_frame by (reflexivity || discriminate). exact Htrigger. }
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate)
    as Hsafe_update.
  pose proof (sail_macro_illegal_from_handler effects (input_step_no i) (input_exit_wait i)
    s mem s_irq mem execution mem trapped mem (ST.HART_ACTIVE tt) info ti t_active t_handler)
    as Hknown.
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hupdate, Hbody, Hhandler.
  destruct (Hknown Hupdate Hactive Hbody Hhandler Hactive_trap Htrigger_trap) as (expected & Hexpected).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hupdate, Hbody, Hhandler.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) (input_exit_wait i)
      (fun _ => true) s mem false (tick_clock_state (interrupt_try_step_state trapped)) mem expected).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  intros waiting final final_mem trace Hrun.
  rewrite Htick in Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (-> & _ & _ & _).
  eapply sail_scalar_macro_nonretiring_from_handler_slot16_safe_trace;
    try eassumption; constructor.
Qed.

Theorem sail_scalar_certify_exact_board_unimplemented_pmp_machine_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  scalar_unimplemented_pmp_target target ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (scalar_unimplemented_pmp_word target operand rd immediate op))
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
    Some dest ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled Htick Htarget HS Hupdate Hactive Htrigger Hpriv
    Hdispatch Hreenter Hfetch Hdomain Help Hvec.
  exact (proj2 (sail_scalar_certify_exact_board_unimplemented_pmp_machine_round_from_phases_with_active
    ram_size cs rom ram i s s_irq fetched fetched_mem target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest Htick Htarget HS Hupdate Hactive
    Htrigger Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec)).
Qed.
