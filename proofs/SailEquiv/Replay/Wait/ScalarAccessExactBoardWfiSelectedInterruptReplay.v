(** * Append an arbitrated interrupt to a checked WFI wake schedule *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaActiveInterrupt
  ScalarAccessBoardExactPmaScheduleComposition ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessPmpSlot16 ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiWaitingEndpoint ScalarAccessExactBoardWfiWaitingSourceProjection
  ScalarAccessExactBoardWfiWaitingSourceScheduleReplay ScalarAccessExactBoardWfiTimerCompare
  IrqEquivPriorityDispatch ScalarAccessBoardExactPmaSourceLabelledRelaxed DirectRelaxedBoard.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_wfi_sampled_times_length count clint :
  length (scalar_wfi_sampled_times count clint) = count.
Proof.
  revert clint. induction count as [|count IH]; intro clint.
  - reflexivity.
  - cbn [scalar_wfi_sampled_times length]. now rewrite IH.
Qed.

Lemma scalar_wfi_timer_still_pending_after_compare (time compare : word64) :
  let sampled := Z.max (bv_unsigned time) (bv_unsigned compare) in
  (sampled + 1 < 2 ^ 64 \/ bv_unsigned compare = 0) ->
  bv_unsigned compare <= (sampled + 1) mod 2 ^ 64.
Proof.
  intros sampled [Hnowrap|Hzero].
  - assert (Hcompare : bv_unsigned compare <= sampled) by apply Z.le_max_r.
    pose proof (proj1 (bv_unsigned_in_range 64 compare)) as Hnonneg.
    rewrite Z.mod_small by lia. lia.
  - rewrite Hzero. exact (proj1 (Z.mod_pos_bound (sampled + 1) (2 ^ 64) ltac:(lia))).
Qed.

Theorem scalar_exact_board_wake_then_selected_interrupt_replay `{FloatOps}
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
    scalar_exact_board_source_labelled_schedule sys h
      (map (fun label => (mkHartMacroObservation label [], [])) (labels ++ [outcome])) sys' next /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final.
Proof.
  intros board labels target outcome next sys' Hsource Hboundary Hslot Hselected
    Hmachine Hsupervisor Hepc Hsd.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource count eq_refl)
    as Hhart.
  assert (Hawake : hart_wait hf = false) by (rewrite Hhart; reflexivity).
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule
    0x80000000 sys h inputs labels sysf hf Hsource s Hboundary Hslot)
    as (rounds & sf & Hprefix & Hschedule & Hfinal & _ & _).
  destruct (scalar_exact_board_pending_interrupt_macro 0x80000000 sysf hf sf step_no irq
    Hfinal Hawake Hselected Hmachine Hsupervisor Hepc Hsd)
    as (final & trace & Hsource_irq & Hrun & Hlabel & Hclock & Hboundary').
  assert (Hlabels : scalar_exact_board_source_labelled_schedule sys h
      (map (fun label => (mkHartMacroObservation label [], [])) (labels ++ [outcome])) sys' next).
  { rewrite map_app.
    eapply scalar_exact_board_source_labelled_schedule_app.
    - exact (scalar_exact_board_wfi_waiting_schedule_projects_labels _ _ _ _ _ _ Hsource).
    - destruct Hclock as [[Hpath _ _] _].
      refine (ScalarSourceLabelledNext sysf hf (mkHartMacroObservation outcome [])
        sys' next [] sys' next _ (ScalarSourceLabelledDone _ _)).
      exact (conj (or_introl Hsource_irq) Hpath). }
  exists rounds, final, trace. split.
  - eapply sail_macro_schedule_app_outcomes; [exact Hschedule|exact Hprefix|].
    econstructor; [exact Hrun|exact Hlabel|constructor].
  - split; [exact Hlabels|]. split; [|exact Hboundary'].
    exact (scalar_exact_board_source_labelled_schedule_in_relaxed_board _ _ _ _ _ Hlabels).
Qed.
