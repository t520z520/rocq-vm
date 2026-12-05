From Stdlib Require Import ZArith Bool.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  SailIrqUpdate MacroSchedule ClintEquiv_Profile ClintEquiv_Inputs SigEquiv.

Open Scope Z_scope.

Record R_sail_board_devices (sys : SysState) (s : ST.regstate) : Prop := {
  sail_board_clint_agrees : R_clint_hart_zero (sys_clint sys) s;
  sail_board_signals_agree : R_sail_sig (sys_sig sys) s
}.

Definition sail_board_macro_input ram_size sys step_no exit_wait : macro_input :=
  {| input_irqs := derive_irqs (sail_rva20s64_board_config ram_size) sys 0;
     input_mtime := clint_mtime (sys_clint sys);
     input_step_no := step_no;
     input_exit_wait := exit_wait;
     input_tick := fun _ => true |}.

Theorem sail_board_samples_current_time ram_size sys step_no exit_wait s :
  R_sail_board_devices sys s ->
  macro_clock_inputs_agree (sail_board_macro_input ram_size sys step_no exit_wait) s.
Proof.
  intros [Hclint _]. split; [intros []; reflexivity |].
  cbn [sail_board_macro_input input_mtime]. symmetry.
  now apply (R_clint_mtime _ _ Hclint).
Qed.

Theorem sail_board_msip_input fallback ram_size sys step_no exit_wait s :
  R_sail_board_devices sys s ->
  let i := sail_board_macro_input ram_size sys step_no exit_wait in
  exists tr, sail_run (with_registers fallback) (Sail.machine_software_interrupt_pending tt)
    s (bool_to_bv 1 (irq_msip (input_hart_irqs i))) s tr.
Proof.
  intros [Hclint [Hsig _]] i.
  destruct (clint_hart_zero_step_inputs (sys_clint sys) s false false exit_wait Hclint)
    as [_ _ Hmsip].
  destruct (msi_pending_runs fallback s) as [tr Hrun].
  change (@access_vec_dec 32 (ST.register_lookup r_msip s) 0 =
    bool_to_bv 1 (clint_get_msip (sys_clint sys) 0)) in Hmsip.
  change (ST.register_lookup r_sig_msip s = bool_to_bv 1 (sail_sig_msip (sys_sig sys)))
    in Hsig.
  rewrite Hmsip, Hsig in Hrun.
  exists tr.
  change (sail_run (with_registers fallback) (Sail.machine_software_interrupt_pending tt)
    s (bool_to_bv 1 (clint_get_msip (sys_clint sys) 0 || sail_sig_msip (sys_sig sys))) s tr).
  assert (Hor : forall a b,
    @or_vec 1 (bool_to_bv 1 a) (bool_to_bv 1 b) = bool_to_bv 1 (a || b)).
  { intros [] []; apply bv_eq; reflexivity. }
  now rewrite Hor in Hrun.
Qed.

Theorem sail_board_tick_preserves_device_relation i sys after s :
  R_sail_board_devices sys s -> virt_clint_advance i sys after ->
  R_sail_board_devices after (tick_clock_state s).
Proof.
  intros [Hclint Hsig] Htick. unfold virt_clint_advance in Htick. subst after.
  constructor.
  - cbn [sys_clint]. now apply clint_clock_tick_preserves_R_hart_zero.
  - cbn [sys_sig]. unfold R_sail_sig in *.
    now repeat rewrite tick_clock_lookup_other by reflexivity.
Qed.
