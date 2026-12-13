(** * A finite WFI schedule exhausts its budget when all wake sources are disabled *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness
  SeqMacroOutcome ScalarAccessBoardWaiting ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_source_waiting_schedule_disabled `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  hart_wait h = true ->
  csr_mie (hart_csr h) = Z_to_bv 64 0 ->
  labels = repeat HWfiIdle (length inputs) /\
  hart_wait hf = true /\ csr_mie (hart_csr hf) = Z_to_bv 64 0.
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwaiting Hmacro Hendpoint Hsource Htail IH]; intros Hwait Hmie.
  - exact (conj eq_refl (conj Hwait Hmie)).
  - set (board := sail_rva20s64_board_config ram_size).
    set (irqs := derive_irqs board sys 0).
    set (mtime := clint_mtime (sys_clint sys)).
    assert (Hquiet : pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0).
    { unfold pending_interrupts. rewrite Hmie.
      apply bv_eq. rewrite bv_and_unsigned.
      change (Z.land (bv_unsigned (get_mip (hart_csr h) irqs mtime)) 0 = 0).
      apply Z.land_0_r. }
    assert (Hexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (board_to_platform_cfg board 0) irqs mtime h (sys_ram sys) _ _ _ Hwait Hexit Hmacro)
      as (Houtcome & Hhart & _).
    injection Houtcome as Houtcome.
    unfold waiting_wfi_outcome in Houtcome.
    unfold step_waiting_wfi in Hhart.
    rewrite Hquiet, Hexit in Houtcome, Hhart.
    change (outcome = HWfiIdle) in Houtcome.
    change (h' = tick_waiting_hart h) in Hhart.
    assert (Hwait' : hart_wait h' = true) by (rewrite Hhart; exact Hwait).
    assert (Hmie' : csr_mie (hart_csr h') = Z_to_bv 64 0) by (rewrite Hhart; exact Hmie).
    destruct (IH Hwait' Hmie') as (Hlabels & Hfinal_wait & Hfinal_mie).
    split; [now rewrite Houtcome, Hlabels|now split].
Qed.

Theorem scalar_exact_board_wfi_waiting_disabled_replay `{FloatOps}
    ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  csr_mie (hart_csr h) = Z_to_bv 64 0 ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (repeat HWfiIdle fuel) /\
    scalar_exact_board_source_waiting_schedule ram_size sys h
      inputs (repeat HWfiIdle fuel) sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers fuel step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times fuel (sys_clint sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = true /\ csr_mie (hart_csr hf) = Z_to_bv 64 0 /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem Hboundary Hwait Hmie Hslot.
  destruct (scalar_exact_board_wfi_waiting_schedule_preserves_slot16
    ram_size fuel sys h s step_no Hboundary Hwait Hslot)
    as (inputs & rounds & labels & sysf & hf & sf & Hsail & Hsource & Hsteps
      & Hfinal & Htraces & Hfinal_slot & Hnumbers & Hfuel & Hstop & Hshape).
  destruct (scalar_exact_board_source_waiting_schedule_disabled
    ram_size sys h inputs labels sysf hf Hsource Hwait Hmie)
    as (Hlabels & Hfinal_wait & Hfinal_mie).
  destruct Hstop as [Hlength | Hwoke]; [|congruence].
  pose proof (scalar_exact_board_source_waiting_schedule_sampled_times
    ram_size sys h inputs labels sysf hf Hsource) as Htimes.
  rewrite Hlabels, Hlength in Hsail, Hsource.
  rewrite Hlength in Hnumbers, Htimes.
  exists inputs, rounds, sysf, hf, sf.
  exact (conj Hsail (conj Hsource (conj Hnumbers (conj Htimes (conj Hsteps
    (conj Hfinal (conj Hfinal_wait (conj Hfinal_mie (conj Htraces Hfinal_slot))))))))).
Qed.
