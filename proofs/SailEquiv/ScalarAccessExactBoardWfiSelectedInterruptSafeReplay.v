(** * Slot-16 safety of a checked wake and its actual selected interrupt *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs SailMacro MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaScheduleComposition
  ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardWfiWaitingEndpoint
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingSourceScheduleReplay
  ScalarAccessBoardExactPmaActiveInterrupt ScalarAccessExactBoardPendingInterruptSafeFromBoundary
  IrqEquivPriorityDispatch.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wake_then_interrupt_has_certified_trace `{FloatOps}
    sys h s count inputs sysf hf step_no irq :
  let board := sail_rva20s64_board_config 0x80000000 in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  let target := sail_target_of_source_irq (hart_csr hf) (hart_priv hf) irq in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  let next := apply_trap hf true (interrupt_code irq) (Z_to_bv 64 0) in
  let sys' := scalar_source_board_tick (scalar_source_board next sysf (sys_ram sysf)) in
  scalar_exact_board_source_waiting_schedule 0x80000000 sys h inputs labels sysf hf ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_pmp_slot16_not_tor_locked s ->
  select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
    (clint_mtime (sys_clint sysf)) = Some irq ->
  (target = ST.Machine ->
    (bv_extract 0 2 (csr_mtvec (hart_csr hf)) = Z_to_bv 2 0 \/
     bv_extract 0 2 (csr_mtvec (hart_csr hf)) = Z_to_bv 2 1) /\
    bv_bit (csr_mstatus (hart_csr hf)) 39 = false /\
    bv_bit (csr_mstatus (hart_csr hf)) 38 = false) ->
  (target = ST.Supervisor ->
    bv_extract 0 2 (csr_stvec (hart_csr hf)) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_stvec (hart_csr hf)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc hf) = hart_pc hf ->
  mstatus_sync_sd (csr_mstatus (hart_csr hf)) = csr_mstatus (hart_csr hf) ->
  exists rounds final trace,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false])
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)])
      (labels ++ [outcome]) /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round))
      (rounds ++ [(false, final, mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf), trace)]) /\
    scalar_pmp_slot16_not_tor_locked final /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final.
Proof.
  intros board labels target outcome next sys' Hsource Hboundary Hslot Hselected
    Hmachine Hsupervisor Hepc Hsd.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource count eq_refl)
    as Hhart.
  assert (Hawake : hart_wait hf = false) by (rewrite Hhart; reflexivity).
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule
    0x80000000 sys h inputs labels sysf hf Hsource s Hboundary Hslot)
    as (rounds & sf & Hprefix & Hschedule & Hwake & Hguard & Hsafe_prefix).
  pose proof (scalar_exact_board_selected_interrupt_round_safe sysf hf sf step_no irq
    Hwake Hawake Hselected (fun Hm => proj1 (Hmachine Hm)) Hsupervisor) as Hcertificate.
  destruct (scalar_exact_board_pending_interrupt_macro 0x80000000 sysf hf sf step_no irq
    Hwake Hawake Hselected Hmachine Hsupervisor Hepc Hsd)
    as (final & trace & _ & Hrun & Hlabel & _ & Hboundary').
  pose proof (Hcertificate _ _ _ _ Hrun) as Hsafe.
  assert (Hfinal_guard : scalar_pmp_slot16_not_tor_locked final).
  { unfold sail_macro_step in Hrun.
    exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Hsafe Hguard). }
  exists rounds, final, trace. split.
  - eapply sail_macro_schedule_app_outcomes; [exact Hschedule|exact Hprefix|].
    econstructor; [exact Hrun|exact Hlabel|constructor].
  - split; [|exact (conj Hfinal_guard Hboundary')].
    apply Forall_app. split; [exact Hsafe_prefix|].
    constructor; [exact Hsafe|constructor].
Qed.
