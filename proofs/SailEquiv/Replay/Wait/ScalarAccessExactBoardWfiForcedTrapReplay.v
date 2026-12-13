(** * A checked unforced waiting prefix followed by an explicit Supervisor exit *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs SailMacro MacroSchedule ScheduledOutcomeUniqueness BoundaryOutcomeAgreement
  SeqMacroOutcome HartStateEquiv ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaScheduleComposition ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiWaitingSourceScheduleReplay ScalarAccessExactBoardWfiNextClockSample
  ScalarAccessExactBoardWfiForcedTrapMacroAgreement.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_idle_then_forced_wfi_trap_replay `{FloatOps}
    sys h s count inputs sysf hf step_no :
  let board := sail_rva20s64_board_config 0x80000000 in
  let i := sail_board_macro_input 0x80000000 sysf step_no true in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let memf := mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) in
  let cause := exception_code ExcIllegalInstr in
  let tval := Z_to_bv 64 0x10500073 in
  let outcome := HTrap false cause tval in
  let next := apply_trap hf false cause tval in
  let delegated := bv_bit (csr_medeleg (hart_csr hf)) (Z.to_N cause) in
  let vector := if delegated then csr_stvec (hart_csr hf) else csr_mtvec (hart_csr hf) in
  scalar_exact_board_source_waiting_schedule 0x80000000 sys h inputs
    (repeat HWfiIdle count) sysf hf ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_wait hf = true ->
  hart_priv hf = PrivS ->
  bv_bit (csr_mstatus (hart_csr hf)) mstatus_TW_bit = true ->
  pending_interrupts (hart_csr hf) (derive_irqs board sysf 0) (input_mtime i) = Z_to_bv 64 0 ->
  legalize_epc (hart_pc hf) = hart_pc hf ->
  mstatus_sync_sd (csr_mstatus (hart_csr hf)) = csr_mstatus (hart_csr hf) ->
  (delegated = false -> bv_bit (csr_mstatus (hart_csr hf)) 39 = false /\
    bv_bit (csr_mstatus (hart_csr hf)) 38 = false) ->
  (bv_extract 0 2 vector = Z_to_bv 2 0 \/ bv_extract 0 2 vector = Z_to_bv 2 1) ->
  exists rounds final trace,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      (inputs ++ [i]) (rounds ++ [(false, final, memf, trace)])
      (repeat HWfiIdle count ++ [outcome]) /\
    map input_mtime (inputs ++ [i]) = scalar_wfi_sampled_times (S (length inputs)) (sys_clint sys) /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (input_hart_irqs i) (input_mtime i) (bus_route_step board (MasterHart 0))
      hf sysf (mkHartMacroObservation outcome []) next sysf /\
    R_hart next final /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round))
      (rounds ++ [(false, final, memf, trace)]) /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board i mem memf cause tval outcome next delegated vector Hsource Hboundary
    Hslot Hwait Hpriv Htw Hquiet Hepc Hstatus Hmachine Hvector.
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule 0x80000000
    sys h inputs (repeat HWfiIdle count) sysf hf Hsource s Hboundary Hslot)
    as (rounds & sf & Hprefix & Hschedule & Hrelated & Hguard & Hsafe_prefix).
  destruct (scalar_exact_board_scheduled_wfi_trap_macro_agrees sysf hf sf step_no
    Hrelated Hwait Hpriv Htw Hquiet Hepc Hstatus Hmachine Hvector)
    as (Hsource_trap & (final & trace & Hrun & Hlabel & Hfinal) & Hcertificate).
  pose proof (Hcertificate _ _ _ _ Hrun) as Hsafe.
  assert (Hfinal_guard : scalar_pmp_slot16_not_tor_locked final).
  { unfold sail_macro_step in Hrun.
    exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Hsafe Hguard). }
  exists rounds, final, trace. split.
  - eapply sail_macro_schedule_app_outcomes; [exact Hschedule|exact Hprefix|].
    econstructor; [exact Hrun|exact Hlabel|constructor].
  - split.
    { exact (scalar_exact_board_source_waiting_schedule_next_clock_sample
        _ _ _ _ _ _ _ step_no true Hsource). }
    split; [exact Hsource_trap|].
    split; [exact Hfinal|].
    split; [|exact Hfinal_guard].
    apply Forall_app. split; [exact Hsafe_prefix|].
    constructor; [exact Hsafe|constructor].
Qed.
