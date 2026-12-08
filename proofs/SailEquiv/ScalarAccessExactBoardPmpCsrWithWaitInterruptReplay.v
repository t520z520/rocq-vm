(** * Exact PMP CSR, interrupt, WFI, and certified MMIO reset replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SailMacroOutcome SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ClockBridge IrqEquivTimerProfile ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessWfiIdleSlot16Trace
  ScalarAccessExactBoardPmpCsrWithUnimplementedReplay
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase ScalarAccessExactBoardWfiIdleLabelledPhase
  ScalarAccessExactBoardWfiWakeLabelledPhase ScalarAccessExactBoardPendingInterruptCertificate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section WaitAndPmpReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_wait_idle_phases initial_ram disk sectors i s mem \/
  scalar_exact_board_wfi_wake_round_phases i s mem \/
  scalar_exact_board_ordinary_interrupt_round_phases i s mem.

Theorem scalar_exact_board_replay_pmp_csr_with_wait_and_interrupt_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_pmp_csr_with_wait_idle_from_phases
    initial_ram disk sectors inputs boundaries sf memf).
  assert (Htransport : forall start memory xs bs sf' memf',
      sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases start memory xs bs sf' memf' ->
      sail_macro_schedule handle (scalar_exact_board_pmp_csr_or_wait_idle_phases initial_ram disk sectors) start memory xs bs sf' memf').
  {
    intros start memory xs bs sf' memf' Hschedule'.
    induction Hschedule' as
      [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
    - constructor.
    - econstructor; [|exact Hrun|exact IH].
      destruct Hphases as [Hcovered | [Hwake | Hinterrupt]].
      + exact Hcovered.
      + left. left. right. intros _.
        exact (scalar_exact_board_wfi_wake_phases_supply_certificate initial_ram disk sectors i s mem Hwake).
      + left. left. right. intros _.
        exact (scalar_exact_board_ordinary_interrupt_phases_supply_certificate initial_ram disk sectors i s mem Hinterrupt).
  }
  exact (Htransport _ _ _ _ _ _ Hschedule).
Qed.

End WaitAndPmpReplay.
