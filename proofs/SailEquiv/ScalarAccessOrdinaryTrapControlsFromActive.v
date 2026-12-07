(** * Ordinary offset-adjusted synchronous trap postludes preserve board controls *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge HartStateEquiv MemComposition
  EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTimerProfile IrqEquivTrapBoundary
  ScalarAccessBoardControls ScalarAccessBoardClockProfile
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessSupervisorTrap
  ScalarAccessBoardTrapExcinstOffset ScalarAccessBoardAmoMisaligned
  ScalarAccessRetiredMacro ScalarAccessTrappedMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

(** The generated exception postlude preserves the controls at the instruction
    body's endpoint. Determinism transfers that frame to the observed macro. *)
Theorem scalar_ordinary_offset_trap_controls_from_active
    board step_no s s_irq body h_body mem exc exception va access_va reported info
    ti tb waiting final final_mem trace :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  scalar_address_exception exc exception ->
  R_hart h_body body ->
  hart_wait h_body = false ->
  scalar_board_clock_filters_clear body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_body) = hart_pc h_body ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) access_va ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body), info))
    (body, mem) tb ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  scalar_board_controls_preserved body final.
Proof.
  intros handle cs priv code ctx delegated vec Hkind Hbody Hwait Hzero HS Hepc Hsd Hmachine
    Hvec Hirq Hirq_active Hoffset Hactive Hactual.
  set (target := if delegated then ST.Supervisor else ST.Machine).
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body target Hzero)) as Hclock.
  destruct (scalar_address_exception_postlude_agrees board mem h_body body exc exception va
    Hkind Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & _).
  destruct (ScalarAccessBoardAmoMisaligned.scalar_amo_fault_dispatch board mem body handler ctx info th Hhandler)
    as (thandler & Hcanonical_dispatch).
  rewrite transform_exception_context_no_h, MemComposition.bind_return in Hcanonical_dispatch.
  pose proof (sail_board_with_excinst_offset_trap_dispatch
    (ST.register_lookup sail_priv_reg body) (sail_pc body) ctx reported access_va info
    (eq_sym Hoffset)) as Hdispatch_eq.
  rewrite <- Hdispatch_eq in Hcanonical_dispatch.
  destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem body mem
    handler mem (ST.register_lookup sail_priv_reg body) reported (sail_pc body) info ti tb thandler
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) Hirq_active
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hcanonical_dispatch)
    Hhandler_active Htrigger) as (canonical_trace & Hcanonical).
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false
    (tick_clock_state (interrupt_try_step_state handler)) mem canonical_trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (_ & Hfinal & _ & _).
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) va
     else sync_write_state body (sail_pc body) (Z_to_bv 6 code) va)
    (hart_pc (apply_trap h_body false code va))) in Hhandler_state.
  rewrite Hfinal, Hhandler_state.
  intros r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction.
  all: rewrite scalar_trap_macro_lookup_other by reflexivity.
  all: destruct delegated; [apply supervisor_sync_store_state_frame | apply sync_write_state_frame];
    discriminate.
Qed.
