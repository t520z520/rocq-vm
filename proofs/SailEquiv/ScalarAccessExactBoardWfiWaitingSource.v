(** * Match a supplied labelled source WFI waiting step at the exact boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessBoardWaiting
  ScalarAccessBoardExactPmaBoundary ScalarAccessSourceBoardMacro
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessExactBoardWfiWaitingRound.

Theorem scalar_exact_board_wfi_waiting_round_matches_source
    `{FloatOps} ram_size sys h s step_no observation h' ram' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram') in
  let handle := sail_scalar_physical_effects board in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
    observation h' ram' ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true)
      s mem (hart_wait h') final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem (hart_wait h') trace
      (macro_boundary_outcome observation) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final /\
    ram' = sys_ram sys /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board cfg irqs mtime mem bus sys' handle Hboundary Hwait Hslot Hsource.
  destruct (scalar_exact_board_wfi_waiting_round_preserves_slot16
    ram_size sys h s step_no Hboundary Hwait Hslot)
    as (matched & hm & final & trace & Hrun & Hlabel & Hmatch & Hsteps
      & Hrelated & Hendpoint & _ & Hwaiting & Hsafe & Hslot').
  assert (Hquiet : irq_exit_wfi irqs = false) by reflexivity.
  destruct (scalar_waiting_source_unique bus cfg irqs mtime h (sys_ram sys)
    observation h' ram' Hwait Hquiet Hsource) as (Hobs & Hhart & Hram).
  destruct (scalar_waiting_source_unique bus cfg irqs mtime h (sys_ram sys)
    _ hm _ Hwait Hquiet Hmatch) as (Hobs_match & Hhart_match & _).
  rewrite <- Hobs_match in Hobs.
  assert (Hequal : h' = hm) by now rewrite Hhart, Hhart_match.
  subst observation ram' matched.
  unfold sys'. rewrite Hequal.
  exists final, trace.
  rewrite Hwaiting.
  split; [exact Hrun|]. split; [exact Hlabel|].
  split; [exact Hsteps|]. split; [exact Hrelated|].
  split; [reflexivity|now split].
Qed.
