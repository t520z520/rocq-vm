(** * A WFI waiting schedule has at most one wake, at its final boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs SeqMacroOutcome
  ScalarAccessBoardWaiting ScalarAccessExactBoardWfiWaitingSchedule.

Import ListNotations.

Local Lemma scalar_source_waiting_schedule_after_wake `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  hart_wait h = false -> labels = [] /\ hf = h.
Proof.
  destruct 1; intro Hawake; [now split|congruence].
Qed.

Theorem scalar_exact_board_source_waiting_schedule_outcomes `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  hart_wait h = true ->
  exists idle_count : nat,
    labels = repeat HWfiIdle idle_count ++ (if hart_wait hf then [] else [HWfiWake]).
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwaiting Hmacro Hendpoint Hsource Htail IH]; intro Hwait.
  - exists O. now rewrite Hwait.
  - set (board := sail_rva20s64_board_config ram_size).
    set (irqs := derive_irqs board sys 0).
    set (mtime := clint_mtime (sys_clint sys)).
    assert (Hexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (board_to_platform_cfg board 0) irqs mtime h (sys_ram sys) _ _ _ Hwait Hexit Hmacro)
      as (Houtcome & Hhart & _).
    injection Houtcome as Houtcome.
    unfold waiting_wfi_outcome in Houtcome.
    unfold step_waiting_wfi in Hhart.
    destruct (bool_decide (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0)).
    + subst outcome.
      assert (Hwake : hart_wait h' = false) by (rewrite Hhart; reflexivity).
      destruct (scalar_source_waiting_schedule_after_wake _ _ _ _ _ _ _ Htail Hwake)
        as [-> ->].
      exists O. now rewrite Hwake.
    + rewrite Hexit in Houtcome, Hhart. subst outcome.
      assert (Hidle : hart_wait h' = true) by (rewrite Hhart; exact Hwait).
      destruct (IH Hidle) as (idle_count & ->).
      exists (S idle_count). reflexivity.
Qed.
