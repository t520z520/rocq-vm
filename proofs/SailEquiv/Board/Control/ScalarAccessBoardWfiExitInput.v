(** * Scheduler exit and default board input for a waiting Supervisor hart *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailBoardInputs SeqMacroOutcome WfiEquivWake.

Open Scope Z_scope.

Theorem scalar_board_forced_wfi_exit_takes_trap ram_size sys step_no h :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let scheduled := input_hart_irqs (sail_board_macro_input ram_size sys step_no true) in
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0 ->
  step_waiting_wfi irqs mtime h = tick_waiting_hart h /\
  step_waiting_wfi scheduled mtime h =
    apply_trap h false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x10500073) /\
  step_waiting_wfi scheduled mtime h <> step_waiting_wfi irqs mtime h.
Proof.
  intros board irqs mtime scheduled Hwaiting Hpriv Htw Hidle.
  assert (Hdefault : step_waiting_wfi irqs mtime h = tick_waiting_hart h).
  { apply step_waiting_wfi_timed_stay.
    - exact Hidle.
    - reflexivity. }
  assert (Hforced : step_waiting_wfi scheduled mtime h =
    apply_trap h false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x10500073)).
  { apply step_waiting_wfi_forced_tw_trap.
    - exact Hidle.
    - reflexivity.
    - unfold wfi_tw_fault. rewrite Hpriv. exact Htw. }
  split; [exact Hdefault|]. split; [exact Hforced|].
  rewrite Hforced, Hdefault. intro Heq.
  pose proof (f_equal hart_wait Heq) as Hwait_eq.
  unfold apply_trap in Hwait_eq.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false
    (exception_code ExcIllegalInstr) (Z_to_bv 64 0x10500073)) as [[priv pc] cs].
  change (false = hart_wait h) in Hwait_eq.
  rewrite Hwaiting in Hwait_eq. discriminate.
Qed.

Theorem scalar_board_forced_wfi_exit_labelled `{FloatOps} ram_size sys step_no h :
  let board := sail_rva20s64_board_config ram_size in
  let mtime := clint_mtime (sys_clint sys) in
  let i := sail_board_macro_input ram_size sys step_no true in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  hart_wait h = true ->
  hart_priv h = PrivS ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr h) (derive_irqs board sys 0) mtime = Z_to_bv 64 0 ->
  hart_labeled_boundary_action translate_addr_direct (board_to_platform_cfg board 0)
    (input_hart_irqs i) mtime h (HTrap false cause tval) HInternal
    (apply_trap h false cause tval).
Proof.
  intros board mtime i cause tval Hwaiting Hpriv Htw Hidle.
  pose proof (proj1 (proj2 (scalar_board_forced_wfi_exit_takes_trap
    ram_size sys step_no h Hwaiting Hpriv Htw Hidle))) as Hforced.
  change (step_waiting_wfi (input_hart_irqs i) mtime h = apply_trap h false cause tval) in Hforced.
  assert (Hidle_scheduled : pending_interrupts (hart_csr h) (input_hart_irqs i) mtime = Z_to_bv 64 0)
    by exact Hidle.
  assert (Houtcome : waiting_wfi_outcome (input_hart_irqs i) mtime h = HTrap false cause tval).
  { unfold waiting_wfi_outcome, wfi_tw_fault.
    rewrite Hidle_scheduled, Hpriv, Htw. reflexivity. }
  rewrite <- Houtcome, <- Hforced.
  apply LabeledBoundaryWait. exact Hwaiting.
Qed.
