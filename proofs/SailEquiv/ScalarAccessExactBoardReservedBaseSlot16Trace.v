(** * Exact-board clocked trace safety for a rejected base encoding *)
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
  ScalarAccessExactBoardRamFetchRegisterFrame ScalarAccessOrdinaryIllegalSlot16Trace
  ScalarAccessBoardExactPmaReservedBaseOpcode
  ScalarAccessMachineExceptionSlot16Trace ScalarAccessActiveBaseSlot16Trace ScalarAccessInterruptSlot16Trace
  ScalarAccessTryStepNonretiringSlot16Trace ScalarAccessClockSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_scalar_pure_base_illegal_active_slot16_safe_run board step_no s mem fetched
    raw reentrant t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let priv := ST.register_lookup sail_priv_reg s in
  let instruction := ST.ILLEGAL raw in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  Sail.ext_decode raw = ST.returnM instruction ->
  sail_run effects (Sail.dispatchInterrupt priv) (s, mem) None (s, mem) t_dispatch ->
  Forall scalar_pmp_slot16_event_safe t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  Forall scalar_pmp_slot16_event_safe t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists trace, sail_run effects (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, active_base_instruction_info s raw instruction reentrant))
    (execution, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects priv instruction execution Hdecode_eq Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) []).
  { rewrite Hdecode_eq. constructor. }
  assert (Hexec : sail_run effects (Sail.execute instruction) (execution, mem)
    (ST.Illegal_Instruction tt) (execution, mem) []).
  { change (sail_run effects (ST.returnM (ST.Illegal_Instruction tt))
      (execution, mem) (ST.Illegal_Instruction tt) (execution, mem) []). constructor. }
  exact (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched mem fetched mem execution mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch [] []
    (outcome := ST.Illegal_Instruction tt) Hdispatch Hreenter Hfetch Hdecode Help I
    Hexec Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) (Forall_nil _)).
Qed.

Theorem sail_scalar_certify_exact_board_reserved_base_machine_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem
    reentrant ti t_dispatch t_reenter t_fetch dest :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base scalar_reserved_base_word)
    (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s) (Z_to_bv 64 (exception_code ExcIllegalInstr)) =
    Some dest ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled Htick HS Hupdate Hactive Htrigger Hpriv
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
  destruct (sail_scalar_pure_base_illegal_active_slot16_safe_run board (input_step_no i)
    sampled mem sampled scalar_reserved_base_word reentrant t_dispatch t_reenter t_fetch
    scalar_reserved_base_sail_decode Hdispatch Hsafe_dispatch Hreenter Hfetch Hsafe_fetch Help_sampled)
    as (tb & Hbody & Hsafe_body).
  set (raw := scalar_reserved_base_word).
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  set (info := active_base_instruction_info sampled raw (ST.ILLEGAL raw) reentrant) in *.
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = ST.Machine).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hvec_execution : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg execution)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some dest).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  assert (Hactive_execution : ST.register_lookup SailPostlude.sail_hart_state_reg execution = ST.HART_ACTIVE tt).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Htrigger_execution :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg execution = None).
  { unfold execution, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem execution PrivM
    info dest Hpriv_execution HS_execution Hvec_execution Hactive_execution Htrigger_execution)
    as (trapped & th & Hhandler & Hsafe_handler & Hafter & Hno_trigger).
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  exact (sail_scalar_fixed_clock_illegal_round_slot16_safe ram_size i s mem s_irq execution trapped
    info ti tb th Htick Hupdate Hactive Hbody Hhandler Hafter Hno_trigger
    Hsafe_update Hsafe_body Hsafe_handler).
Qed.
