(** * Architectural and physical endpoints under a finite WFI budget *)
From Stdlib Require Import List PeanoNat ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiIdleSuffix
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiPendingSchedule
  ScalarAccessExactBoardWfiWaitingEndpoint ScalarAccessExactBoardWfiBudget.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_pending_budget_endpoint `{FloatOps}
    ram_size fuel first_pending sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := Nat.min fuel (S first_pending) in
  let wakes := Nat.ltb first_pending fuel in
  let idle := Nat.min fuel first_pending in
  let labels := repeat HWfiIdle idle ++ if wakes then [HWfiWake] else [] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  (forall n, (n < first_pending)%nat ->
    scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) n = Z_to_bv 64 0) ->
  scalar_wfi_sample_pending (hart_csr h) (sys_sig sys) (sys_clint sys) first_pending <>
    Z_to_bv 64 0 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers count step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times count (sys_clint sys) /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hf = (if wakes then retire_waiting_wfi else fun waiting => waiting)
      (Nat.iter idle tick_waiting_hart h) /\
    hart_wait hf = Nat.leb fuel first_pending /\
    sys_clint sysf = Nat.iter count clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem count wakes idle labels Hboundary Hwait Hslot Hquiet Hpending.
  destruct (scalar_exact_board_wfi_pending_replay_with_budget
    ram_size fuel first_pending sys h s step_no Hboundary Hwait Hslot Hquiet Hpending)
    as (inputs & rounds & sysf & hf & sf & Hsail & Hsource & Hnumbers & Htimes & _
      & Hfinal & Hfinal_wait & Hsafe & Hfinal_slot).
  change (scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf) in Hsource.
  destruct (scalar_exact_board_source_waiting_schedule_physical_state _ _ _ _ _ _ _ Hsource)
    as (Hclint & Hrom & Hram).
  assert (Hlength : length inputs = count).
  { pose proof (f_equal (@length _) Htimes) as Hlength.
    rewrite map_length in Hlength.
    assert (Hsamples : forall n st, length (scalar_wfi_sampled_times n st) = n).
    { induction n as [|n IH]; intro st; [reflexivity|]. simpl. now rewrite IH. }
    now rewrite Hsamples in Hlength. }
  rewrite Hlength in Hclint.
  exists inputs, rounds, sysf, hf, sf.
  split; [exact Hsail|]. split; [exact Hsource|].
  split; [exact Hnumbers|]. split; [exact Htimes|]. split; [exact Hfinal|].
  split.
  - unfold labels in Hsource.
    destruct wakes.
    + exact (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource idle eq_refl).
    + rewrite app_nil_r in Hsource.
      exact (scalar_exact_board_source_wfi_idle_endpoint _ _ _ _ _ _ _ Hsource idle eq_refl).
  - exact (conj Hfinal_wait (conj Hclint (conj Hrom (conj Hram (conj Hsafe Hfinal_slot))))).
Qed.
