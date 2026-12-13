(** * A certified unforced WFI waiting round with the exact source outcome *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement SailRunDeterminism ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake
  ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiWaitingBoundaryCertificate.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_waiting_round_preserves_slot16
    `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let i := sail_board_macro_input ram_size sys step_no false in
  let pending := pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) in
  let wake := bool_decide (pending <> Z_to_bv 64 0) in
  let outcome := if wake then HWfiWake else HWfiIdle in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists sys' h' final trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem (negb wake) final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem (negb wake) trace outcome /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation outcome []) h' (sys_ram sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') = mem /\
    hart_wait h' = negb wake /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board mem handle i pending wake outcome Hboundary Hwait Hslot.
  pose proof (scalar_exact_board_wfi_boundary_slot16 ram_size sys h s step_no
    Hboundary Hwait) as Hcertificate.
  assert (Hguard : forall w final trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem w final mem trace ->
    Forall scalar_pmp_slot16_event_safe trace /\ scalar_pmp_slot16_not_tor_locked final).
  {
    intros w final trace Hrun.
    pose proof (Hcertificate w final mem trace Hrun) as Hsafe.
    split; [exact Hsafe|].
    unfold sail_macro_step in Hrun.
    exact (sail_scalar_trace_preserves_pmp_slot16 board _ _ _ _ _ _ Hrun Hsafe Hslot).
  }
  destruct (decide (pending = Z_to_bv 64 0)) as [Hquiet | Hpending].
  - assert (Hwake : wake = false).
    { unfold wake. apply bool_decide_false. intros Hneq. exact (Hneq Hquiet). }
    destruct (scalar_exact_board_wfi_idle_macro ram_size sys h s step_no
      Hboundary Hwait Hquiet) as (trace & Hhart_step & Hrun & Hlabel & Hsource & Hrelated).
    unfold outcome. rewrite Hwake.
    eexists _, _, _, trace. split; [exact Hrun|].
    split; [exact Hlabel|]. split; [exact Hhart_step|].
    split; [exact Hsource|]. split; [exact Hrelated|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hwait|exact (Hguard _ _ _ Hrun)].
  - assert (Hwake : wake = true).
    { unfold wake. now apply bool_decide_true. }
    destruct (scalar_exact_board_wfi_wake_macro ram_size sys h s step_no
      Hboundary Hwait Hpending) as (trace & Hhart_step & Hrun & Hlabel & Hsource & Hrelated).
    unfold outcome. rewrite Hwake.
    eexists _, _, _, trace. split; [exact Hrun|].
    split; [exact Hlabel|]. split; [exact Hhart_step|].
    split; [exact Hsource|]. split; [exact Hrelated|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|exact (Hguard _ _ _ Hrun)].
Qed.

Theorem scalar_exact_board_wfi_waiting_round_matches_sail
    `{FloatOps} ram_size sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let i := sail_board_macro_input ram_size sys step_no false in
  let pending := pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) in
  let wake := bool_decide (pending <> Z_to_bv 64 0) in
  let outcome := if wake then HWfiWake else HWfiIdle in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  exists sys' h',
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation outcome []) h' (sys_ram sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' final /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') = final_mem /\
    waiting = negb wake /\ hart_wait h' = waiting /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board mem handle i pending wake outcome Hboundary Hwait Hslot Hrun.
  destruct (scalar_exact_board_wfi_waiting_round_preserves_slot16
    ram_size sys h s step_no Hboundary Hwait Hslot)
    as (sys' & h' & expected & expected_trace & Hexpected & Hlabel & Hsource
      & Hsteps & Hrelated & Hendpoint & Hmem & Hwait' & Hsafe & Hslot').
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hrun Hexpected) as (Hwaiting & Hfinal & Hfinal_mem & Htrace).
  subst waiting final final_mem trace.
  exists sys', h'.
  split; [exact Hlabel|]. split; [exact Hsource|].
  split; [exact Hsteps|]. split; [exact Hrelated|].
  split; [exact Hendpoint|]. split; [exact Hmem|]. split; [reflexivity|].
  split; [exact Hwait'|]. split; assumption.
Qed.
