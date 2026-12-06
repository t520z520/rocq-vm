(** * Generated illegal instruction dispatch after a matched fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge JumpAlignment
  ScalarAccessPmaRangeComposition RvcAddiComposition MemComposition
  ActiveOpImm ScalarAccessActiveLoad SailIrqUpdate SailMacro IrqEquivTrapBoundary
  ScalarAccessMacroObservation BoundaryOutcomeAgreement TryStepIllegal ScalarAccessRetiredMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_rvc_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac active_step H :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [scalar_rvc_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_active_compressed_illegal board mem sampled fetched step_no half
    t_irq t_reenter t_fetch :
  let handle := sail_scalar_physical_effects board in
  let ins := ST.C_ILLEGAL half in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched ins fetched tr) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists tr, sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, active_rvc_redirect_info half sampled ins ins false))
    (body, mem) tr.
Proof.
  intros handle ins body Hc [td Hd] Hirq Hreenter Hfetch Help.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hz)
    as Hzca.
  assert (Hlanding : exists tr, sail_run handle
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hexecute : sail_run handle (Sail.execute ins) (body, mem)
    (ST.Illegal_Instruction tt) (body, mem) []).
  { change (sail_run handle (ST.returnM (ST.Illegal_Instruction tt))
      (body, mem) (ST.Illegal_Instruction tt) (body, mem) []). constructor. }
  unfold Sail.run_hart_active. eexists.
  active_reg.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  active_step Hlp.
  cbn beta iota zeta.
  active_step Hzca.
  cbn beta iota zeta.
  active_reg.
  eapply run_lift_then_catch2; [scalar_rvc_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  cbn [Sail.execute].
  eapply run_lift_then_catch; [scalar_rvc_no_extra | exact Hexecute |].
  cbn beta iota zeta. try rewrite mr_bind_return. constructor.
Qed.

Theorem sail_scalar_active_base_illegal board mem sampled fetched step_no raw
    t_irq t_reenter t_fetch :
  let handle := sail_scalar_physical_effects board in
  let ins := ST.ILLEGAL raw in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  (exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched ins fetched tr) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists tr, sail_run handle (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, active_base_instruction_info sampled raw ins false))
    (body, mem) tr.
Proof.
  intros handle ins body [td Hd] Hirq Hreenter Hfetch Help.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem
    _ _ _ _ _ _ Hd) as Hdecode.
  eapply (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity) sampled mem fetched mem fetched mem body mem
    step_no raw ins false t_irq t_reenter t_fetch td [] (outcome := ST.Illegal_Instruction tt)
    Hirq Hreenter Hfetch Hdecode Help I).
  change (sail_run handle (ST.returnM (ST.Illegal_Instruction tt))
    (body, mem) (ST.Illegal_Instruction tt) (body, mem) []). constructor.
Qed.

(** The postlude uses the original instruction bits as the illegal-instruction
    trap value. Both compressed and base dispatch produce those bits in info. *)
Theorem scalar_sail_illegal_macro_observed_from_handler board step_no s mem s_irq body handler
    info raw ti tb th :
  let handle := sail_scalar_physical_effects board in
  let context := Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw) in
  let final := tick_clock_state (interrupt_try_step_state handler) in
  ST.instr_info_instbits info = raw ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) tb ->
  sail_run handle (Sail.handle_exception context) (body, mem) tt (handler, mem) th ->
  ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None ->
  exists trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace
      (sail_exception_outcome context).
Proof.
  intros handle context final Hraw Hirq Hactive Hbody Hhandler Hhandler_active Htrigger.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (@Sail.zero_extend' 32 64 (ST.instr_info_instbits info)) = context).
  { unfold context. now rewrite Hraw. }
  pose proof Hirq as Hirq_register.
  pose proof Hbody as Hbody_register.
  pose proof Hhandler as Hhandler_register.
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hirq_register, Hbody_register,
    Hhandler_register.
  rewrite <- Hcontext in Hhandler_register.
  destruct (sail_macro_illegal_from_handler handle step_no false s mem s_irq mem body mem
    handler mem (ST.HART_ACTIVE tt) info ti tb th Hirq_register Hactive Hbody_register
    Hhandler_register Hhandler_active Htrigger) as (trace & Hrun).
  exists trace.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  split; [exact Hmacro |].
  eapply sail_scalar_macro_observes_active; try eassumption.
  cbn [sail_architectural_outcome]. now rewrite Hcontext.
Qed.
