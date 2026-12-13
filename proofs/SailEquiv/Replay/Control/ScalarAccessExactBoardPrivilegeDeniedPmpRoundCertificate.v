(** * Exact-board Bare clocked trace safety for denied PMP CSRs *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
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
  ScalarAccessPrivPmpDenied ScalarAccessUnimplementedPmpDenied ScalarAccessExactBoardBareFetchSlot16Trace PmpEquiv TrapEquivSupervisor
  ScalarAccessOrdinaryPendingSetSlot16Trace ScalarAccessOrdinaryIllegalSlot16Trace
  ScalarAccessMachineExceptionSlot16Trace ScalarAccessPmpDeniedActiveSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_certify_exact_board_illegal_csr_bare_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm csr operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let cause := exception_code ExcIllegalInstr in
  let med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool in
  let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  input_tick i = (fun _ => true) ->
  (forall access, Sail.check_CSR_result csr (sail_privilege_of pm) access =
    ST.returnM (ST.CSR_Illegal tt)) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run effects (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (encode_csr_raw csr operand rd immediate op))
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs pm s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) =
    Some dest ->
  (exists trace, sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info sampled
        (encode_csr_raw csr operand rd immediate op)
        (sail_csr_decoded csr operand rd immediate op) reentrant))
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4), mem) trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled cause med delegated vector Htick Hpermission HS Hupdate Hactive Htrigger Hpriv
    Hdispatch Hreenter Hfetch Hdomain Help Hvec.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate)
    as HS_sampled.
  pose proof (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti
    HS Hupdate) as Hsampled_priv.
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled. rewrite Hsampled_priv. exact Hpriv. }
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip
    ram_size cs pm s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  destruct (sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs pm sampled rom ram _ (fetched, fetched_mem) t_fetch Hpriv_sampled Hsample_domain Hfetch)
    as (Hframe & Hsafe_fetch).
  injection Hframe as Hfetched Hfetched_mem. subst fetched fetched_mem.
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled. rewrite (sail_scalar_sample_after_update_mip_register_frame
      board s mem s_irq ti (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate). exact Help. }
  pose proof (sail_scalar_dispatch_ordinary_slot16_safe_trace board sampled mem pm _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  set (raw := encode_csr_raw csr operand rd immediate op).
  set (instruction := sail_csr_decoded csr operand rd immediate op).
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = sail_privilege_of pm).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hdenied : forall access, Sail.check_CSR_result csr
      (ST.register_lookup sail_priv_reg execution) access = ST.returnM (ST.CSR_Illegal tt)).
  { rewrite Hpriv_execution. exact Hpermission. }
  destruct (sail_scalar_csr_denied_active_slot16_safe_run board (input_step_no i) sampled mem
    sampled mem csr operand rd immediate op
    reentrant t_dispatch t_reenter t_fetch Hdispatch Hsafe_dispatch Hreenter Hfetch
    Hsafe_fetch Help_sampled Hdenied) as (t_active & Hbody & Hsafe_body).
  split; [now exists t_active|].
  set (info := active_base_instruction_info sampled raw instruction reentrant) in *.
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hmed_execution : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution = med).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity. exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq
      ti (ST.R_bitvector_64 ST.medeleg) HS eq_refl eq_refl Hupdate). }
  assert (Hvec_execution : Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg execution
     else ST.register_lookup sail_mtvec_reg execution) (Z_to_bv 64 cause) = Some dest).
  { unfold vector in *. destruct delegated; unfold execution, put_sail_nextpc, sampled;
      rewrite register_lookup_set_other by reflexivity.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_stvec_reg HS eq_refl eq_refl Hupdate). exact Hvec.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  assert (Hactive_execution : ST.register_lookup SailPostlude.sail_hart_state_reg execution = ST.HART_ACTIVE tt).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Htrigger_execution : ST.register_lookup SailPostlude.sail_written_trigger_index_reg execution = None).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem execution pm info dest
    Hpriv_execution HS_execution ltac:(cbn zeta; rewrite Hmed_execution; exact Hvec_execution)
    Hactive_execution Htrigger_execution) as (trapped & t_handler & Hhandler & Hsafe_handler & Hafter & Hno_trigger).
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate)
    as Hsafe_update.
  exact (sail_scalar_fixed_clock_illegal_round_slot16_safe ram_size i s mem s_irq execution trapped
    info ti t_active t_handler Htick Hupdate Hactive Hbody Hhandler Hafter Hno_trigger
    Hsafe_update Hsafe_body Hsafe_handler).
Qed.

Theorem sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let cause := exception_code ExcIllegalInstr in
  let med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool in
  let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  input_tick i = (fun _ => true) ->
  scalar_priv_pmp_denied target pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run effects (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (scalar_priv_pmp_word target operand rd immediate op))
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs pm s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) =
    Some dest ->
  (exists trace, sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info sampled
        (scalar_priv_pmp_word target operand rd immediate op)
        (scalar_priv_pmp_insn target operand rd immediate op) reentrant))
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4), mem) trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Htarget.
  exact (sail_scalar_certify_exact_board_illegal_csr_bare_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm (scalar_priv_pmp_addr target)
    operand rd immediate op reentrant ti t_dispatch t_reenter t_fetch dest Htick
    (fun access => sail_priv_pmp_check_denied target pm access Htarget)).
Qed.

Theorem sail_scalar_certify_exact_board_unimplemented_pmp_bare_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let cause := exception_code ExcIllegalInstr in
  let med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool in
  let vector := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  input_tick i = (fun _ => true) ->
  scalar_unimplemented_pmp_target target ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run effects (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (scalar_unimplemented_pmp_word target operand rd immediate op))
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs pm s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr vector (Z_to_bv 64 cause) =
    Some dest ->
  (exists trace, sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt,
      active_base_instruction_info sampled
        (scalar_unimplemented_pmp_word target operand rd immediate op)
        (scalar_unimplemented_pmp_insn target operand rd immediate op) reentrant))
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4), mem) trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Htarget.
  exact (sail_scalar_certify_exact_board_illegal_csr_bare_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm (scalar_unimplemented_pmp_addr target)
    operand rd immediate op reentrant ti t_dispatch t_reenter t_fetch dest Htick
    (fun access => sail_unimplemented_pmp_check_denied target pm access Htarget)).
Qed.
