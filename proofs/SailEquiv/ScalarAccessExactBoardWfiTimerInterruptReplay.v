(** * Exact ordinary interrupt round after a finite machine-timer WFI wait *)
From Stdlib Require Import List ZArith NArith Lia.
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
  ScalarAccessExactBoardWfiTimerInterruptSelection.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_wfi_idle_step_numbers_snoc count start :
  scalar_wfi_idle_step_numbers (S count) start =
  scalar_wfi_idle_step_numbers count start ++ [start + Z.of_nat count].
Proof.
  revert start. induction count as [|count IH]; intro start.
  - cbn [scalar_wfi_idle_step_numbers Z.of_nat]. now rewrite Z.add_0_r.
  - change (start :: scalar_wfi_idle_step_numbers (S count) (start + 1) =
      start :: (scalar_wfi_idle_step_numbers count (start + 1) ++
        [start + Z.of_nat (S count)])).
    rewrite IH, Nat2Z.inj_succ.
    replace (start + 1 + Z.of_nat count) with (start + Z.succ (Z.of_nat count)) by lia.
    reflexivity.
Qed.

Local Lemma scalar_wfi_interrupt_iter_priv h count :
  hart_priv (Nat.iter count tick_waiting_hart h) = hart_priv h.
Proof.
  induction count as [|count IH]; [reflexivity|exact IH].
Qed.

Theorem scalar_exact_board_timer_interrupt_replay_after_wfi `{FloatOps}
    sys h s start inputs sysf hf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let compare := clint_get_mtimecmp (sys_clint sys) 0%nat in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let sampled := Z.max (bv_unsigned (clint_mtime (sys_clint sys))) (bv_unsigned compare) in
  let labels := repeat HWfiIdle count ++ [HWfiWake] in
  let step_no := start + Z.of_nat (S count) in
  let outcome := HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  let next := apply_trap hf true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  let sys' := scalar_source_board_tick (scalar_source_board next sysf (sys_ram sysf)) in
  scalar_exact_board_source_waiting_schedule 0x80000000 sys h inputs labels sysf hf ->
  map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) start ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_pmp_slot16_not_tor_locked s ->
  hart_priv h = PrivM ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true ->
  bv_bit (csr_mideleg (hart_csr h)) 7 = false ->
  bv_unsigned compare <= (sampled + 1) mod 2 ^ 64 ->
  (bv_extract 0 2 (csr_mtvec (hart_csr hf)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr hf)) = Z_to_bv 2 1) ->
  bv_bit (csr_mstatus (hart_csr hf)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr hf)) 38 = false ->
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
    map input_step_no (inputs ++ [sail_board_macro_input 0x80000000 sysf step_no false]) =
      scalar_wfi_idle_step_numbers (S (S count)) start /\
    R_scalar_exact_board_boundary 0x80000000 sys' next final.
Proof.
  intros board compare count sampled labels step_no outcome next sys' Hsource Hnumbers Hboundary Hslot
    Hpriv Hmie Hglobal Hdeleg Htimer Hvec H39 H38 Hepc Hsd.
  pose proof (scalar_exact_board_timer_interrupt_selection_after_wfi
    0x80000000 sys h inputs sysf hf Hsource Hpriv Hmie Hglobal Hdeleg) as Hselected.
  assert (Hcompare : bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64) = true)
    by (apply bool_decide_true; exact Htimer).
  change (select_pending_interrupt (hart_csr hf) (hart_priv hf) (derive_irqs board sysf 0)
     (clint_mtime (sys_clint sysf)) =
     if bool_decide (bv_unsigned compare <= (sampled + 1) mod 2 ^ 64)
     then Some IrqMTimer else None) in Hselected.
  rewrite Hcompare in Hselected.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource count eq_refl)
    as Hhart.
  assert (Hawake : hart_wait hf = false) by (rewrite Hhart; reflexivity).
  assert (Hprivf : hart_priv hf = PrivM).
  { rewrite Hhart.
    change (hart_priv (Nat.iter count tick_waiting_hart h) = PrivM).
    now rewrite scalar_wfi_interrupt_iter_priv. }
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule
    0x80000000 sys h inputs labels sysf hf Hsource s Hboundary Hslot)
    as (rounds & sf & Hprefix & Hschedule & Hfinal & _ & _).
  destruct (scalar_exact_board_pending_interrupt_macro 0x80000000 sysf hf sf step_no IrqMTimer
    Hfinal Hawake Hselected
    ltac:(intro Htarget; exact (conj Hvec (conj H39 H38)))
    ltac:(rewrite Hprivf; intro Htarget; discriminate Htarget)
    Hepc Hsd) as (final & trace & Hsource_irq & Hrun & Hlabel & Hclock & Hboundary').
  exists rounds, final, trace.
  split.
  + eapply sail_macro_schedule_app_outcomes; [exact Hschedule|exact Hprefix|].
    econstructor; [exact Hrun|exact Hlabel|constructor].
  + split.
    * rewrite map_app.
      eapply scalar_exact_board_source_labelled_schedule_app.
      -- exact (scalar_exact_board_wfi_waiting_schedule_projects_labels _ _ _ _ _ _ Hsource).
      -- destruct Hclock as [[Hpath _ _] _].
         refine (ScalarSourceLabelledNext sysf hf (mkHartMacroObservation outcome [])
           sys' next [] sys' next _ (ScalarSourceLabelledDone _ _)).
         exact (conj (or_introl Hsource_irq) Hpath).
    * split; [|exact Hboundary'].
      rewrite map_app, Hnumbers, (scalar_wfi_idle_step_numbers_snoc (S count) start).
      reflexivity.
Qed.
