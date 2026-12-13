(** * Generated machine-timer handler at the scalar board boundary *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge HartStateEquiv
  TrapEquivProjection TrapEquivRegisters TrapEquivMtiRun IrqEquivMtiComposition
  TrapEquivEntry IrqEquivMtiFullState ScalarAccessBoardBoundary ScalarAccessBoardInterruptMacro
  SailRun PCBridge IrqEquivTrapBoundary EcallEbreakEquiv ScalarAccessBoardControls ScalarAccessDirectTranslationCache
  IrqEquivUpdateFull IrqEquivPriorityDispatch IrqEquivActive ScalarAccessUpdateMip PrivEquiv_MretSretMacro SailPhysicalBus
  ScalarAccessSourceBoardMacro MisaPreservation IrqEquivTimerProfile SailBoardInputs
  SeqMacroOutcome BoundaryOutcomeAgreement SailMacro HartTranslationPolicy
  SailScalarPhysicalBus ScalarAccessBoardBoundaryComposition ScalarAccessTrappedMacro
  ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition ScalarAccessMtiHandlerState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** Board-level connector for a real MTI handler run. [Hfinal] is the
    post-tick boundary certificate; a caller can discharge its device, cache,
    control, and software-MIP components with the register frames above and
    the standard board postlude lemmas. *)
Theorem scalar_sail_board_mti_interrupt_macro `{FloatOps}
    ram_size sys h s step_no dest :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let next := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  let s_body := sample_retirement_state (sail_mip_before_callback s) in
  let s_inner := trap_machine_post_state s_body (hart_pc h) in
  let s_trap := put_sail_nextpc s_inner dest in
  let final := tick_clock_state (interrupt_try_step_state s_trap) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some IrqMTimer ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg
    (sample_retirement_state (sail_mip_before_callback s))) mcause_mti = Some dest ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  dest = hart_pc next ->
  R_hart next final ->
  R_sail_board_devices sys' final ->
  R_scalar_direct_translation_cache (hart_tlb next) final ->
  scalar_board_controls_preserved s final ->
  scalar_mip_software_frame (hart_csr next) final ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      irqs mtime (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation (HTrap true (interrupt_code IrqMTimer)
        (Z_to_bv 64 0)) []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace
      (HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys'.
Proof.
  intros board irqs mtime mem next s_body s_inner s_trap final sys'
    Hboundary Hmachine Hwait Hselected HS Htarget Hlegal Hmpv Hgva Hsd Hdest Hhart_final
    Hdevices_final Hcache_final Hcontrols_final Hsoftware_final.
  destruct (scalar_sail_mti_handler_state h s dest
    (scalar_boundary_hart_related _ _ _ Hboundary) Hmachine
    Htarget Hlegal Hmpv Hgva Hsd)
    as (s_generated & tr_generated & trf & Hr & Hstate & Hfrag & Hhandle & Hbody).
  assert (Hs_inner : s_inner = s_generated) by now rewrite Hstate.
  assert (Hhandle_board : exists th, sail_run (sail_scalar_physical_effects board)
      (Sail.handle_interrupt ST.I_M_Timer ST.Machine) (s_body, mem) tt
      (s_trap, mem) th).
  { destruct Hhandle as (th & Hhandle).
    exists th. rewrite Hstate in Hhandle.
    exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hhandle). }
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s (scalar_boundary_hart_related _ _ _ Hboundary) Hwait). }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, sail_mip_before_callback.
    rewrite sample_retirement_lookup_other, register_lookup_set_other by reflexivity.
    exact Hactive. }
  assert (Hactive_trap : ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt).
  { unfold s_trap, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hs_inner, Hstate. rewrite TrapEquivMtiRun.trap_machine_post_state_preserves_hart_state.
    exact Hactive_body. }
  pose proof (TrapEquivMtiRun.trap_machine_post_state_preserves_trigger_index
    s_body (hart_pc h)) as Hno_trigger.
  assert (Hno_trigger_in : ST.register_lookup SailPostlude.sail_written_trigger_index_reg
      (sample_retirement_state (sail_mip_before_callback s)) = None).
  { unfold sail_mip_before_callback. rewrite sample_retirement_lookup_other,
      register_lookup_set_other by reflexivity. exact (R_hart_no_trigger_index _ _
        (scalar_boundary_hart_related _ _ _ Hboundary)). }
  assert (Hno_trigger_out : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None).
  { unfold s_trap, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    change (ST.register_lookup SailPostlude.sail_written_trigger_index_reg
      (trap_machine_post_state s_body (hart_pc h)) = None).
    exact (eq_trans Hno_trigger Hno_trigger_in). }
  assert (Htarget_machine : sail_target_of_source_irq
      (hart_csr h) (hart_priv h) IrqMTimer = ST.Machine).
  { unfold sail_target_of_source_irq. now rewrite Hmachine. }
  assert (Hfinal : R_scalar_board_boundary sys' next final).
  { unfold sys'. eapply scalar_board_boundary_after_ram_step with
      (sys := sys) (h := h) (s := s) (h' := next) (s' := final)
      (ram' := sys_ram sys).
    - exact Hboundary.
    - unfold next. rewrite hart_sbuf_apply_trap.
      exact (scalar_boundary_sbuf_empty _ _ _ Hboundary).
    - exact Hhart_final.
    - exact Hdevices_final.
    - exact Hcache_final.
    - exact Hcontrols_final.
    - exact Hsoftware_final. }
  apply (scalar_sail_board_interrupt_from_handler ram_size sys h s step_no IrqMTimer s_trap
    Hboundary HS Hwait Hselected Hactive
    ltac:(rewrite Htarget_machine; exact Hhandle_board) Hactive_trap Hno_trigger_out Hfinal).
Qed.
