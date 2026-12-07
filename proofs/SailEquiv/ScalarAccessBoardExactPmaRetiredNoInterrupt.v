(** * An observed active retirement excludes a source interrupt *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailPostlude HartStateEquiv ClockBridge
  IrqEquivSelect IrqEquivSourceMipBridge IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaBoundary ScalarAccessSampledActiveInversion ScalarAccessActiveDispatchInversion
  ScalarAccessMacroObservation BoundaryOutcomeAgreement ScalarAccessNoIrqDispatch.

Open Scope Z_scope.

Theorem scalar_exact_board_observed_has_no_interrupt sys h s step_no waiting final final_mem trace outcome :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome ->
  (forall intr, outcome <> HTrap true (uint (Sail.interruptType_bits_forwards intr)) (Z_to_bv 64 0)) ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None.
Proof.
  intros board handle mem irqs mtime Hboundary Hwait Hmacro Hobserved Hnot_interrupt.
  set (irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
    as ([t_update Hupdate] & Hmip & Hmask & Hhart & _ & _ & _ & Hmisa).
  assert (Hsample_active : ST.register_lookup sail_hart_state_reg sampled = ST.HART_ACTIVE tt)
    by exact (R_hart_active h sampled Hhart Hwait).
  assert (Hirq_active : ST.register_lookup sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hsample_active. now rewrite sample_retirement_lookup_other in Hsample_active by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_update Hupdate Hsample_active Hmacro)
    as (observed & (active_regs, active_mem) & t_active & Hactive).
  destruct (sail_scalar_active_dispatch_inversion board step_no sampled mem observed
    (active_regs, active_mem) t_active Hactive) as (dispatch & dispatched & t_dispatch & Hdispatch & Houtcome).
  destruct dispatch as [[intr target]|].
  - destruct Houtcome as [-> _].
    assert (Hinterrupt : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap true (uint (Sail.interruptType_bits_forwards intr)) (Z_to_bv 64 0))).
    { eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive|exact Hmacro|reflexivity]. }
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hmacro Hobserved Hinterrupt)
      as Himpossible.
    exact (False_rect _ (Hnot_interrupt intr Himpossible)).
  - assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
    { change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
      rewrite Hmisa. reflexivity. }
    assert (Hmask_sampled : six_irq_mask (sail_mip_raw sampled)).
    { unfold sampled, sail_mip_raw. rewrite sample_retirement_lookup_other by reflexivity. exact Hmask. }
    assert (Hmip_sampled : source_sail_mip_boundary (hart_csr h) irqs mtime sampled).
    { unfold sampled. now apply scalar_sample_retirement_mip_boundary. }
    destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem irqs mtime
      Hhart HS Hmip_sampled Hmask_sampled) as (expected & Hexpected).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexpected Hdispatch) as (Hresult & _ & _).
    destruct (select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime);
      [discriminate Hresult|reflexivity].
Qed.

Theorem scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None.
Proof.
  intros board handle mem irqs mtime Hboundary Hwait Hmacro Hretired.
  eapply (scalar_exact_board_observed_has_no_interrupt sys h s step_no waiting final final_mem trace
    HRetired Hboundary Hwait Hmacro Hretired).
  intros intr Himpossible. discriminate Himpossible.
Qed.

Theorem scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None.
Proof.
  intros board handle mem irqs mtime Hboundary Hwait Hmacro Htrap.
  eapply (scalar_exact_board_observed_has_no_interrupt sys h s step_no waiting final final_mem trace
    (HTrap false cause trap_address) Hboundary Hwait Hmacro Htrap).
  intros intr Himpossible. discriminate Himpossible.
Qed.
