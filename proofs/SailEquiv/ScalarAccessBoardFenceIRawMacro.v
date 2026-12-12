(** * Successful Sail macro execution of a raw FENCE.I instruction *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailScalarPhysicalBus
  ActiveOpImm PCBridge ClockBridge TryStepSuccess ScalarAccessBoardFenceIFieldsDecode
  ScalarAccessBoardFenceIRawActive ScalarAccessRetiredMacro ScalarAccessMacroObservation
  BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_macro_retired_fencei_raw board step_no exit_wait s s_irq mem
    raw fetched reentrant ti t_dispatch t_reenter t_fetch :
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let instruction := scalar_fencei_fields_instruction
    (bv_extract 20 12 raw) (bv_extract 15 5 raw) (bv_extract 7 5 raw) in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  decode32 raw = Some I_FenceI ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  exists trace,
    sail_macro_step effects step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body)) mem trace /\
    sail_macro_observes_hart_outcome effects step_no exit_wait s mem false trace HRetired.
Proof.
  intros effects sampled instruction body Hsource Hinitial Hupdate Hactive Hdispatch
    Hreenter Hfetch Help Hbody_active Hno_trigger.
  destruct (sail_scalar_run_hart_active_fencei_raw board step_no sampled mem raw
    fetched reentrant t_dispatch t_reenter t_fetch Hsource Hdispatch Hreenter
    Hfetch Help) as (tb & Hrun).
  destruct (sail_scalar_macro_retired_from_active board step_no exit_wait s mem s_irq
    body mem (active_base_instruction_info sampled raw instruction reentrant)
    ti tb Hupdate Hactive Hrun Hbody_active Hno_trigger) as (trace & Hmacro).
  exists trace. split; [exact Hmacro |].
  eapply sail_scalar_macro_observes_active; [exact Hupdate | exact Hactive | exact Hrun | exact Hmacro |].
  rewrite Hinitial. reflexivity.
Qed.
