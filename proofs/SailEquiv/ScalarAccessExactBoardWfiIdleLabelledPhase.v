(** * Labelled admission for an actual exact-board WFI idle round *)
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
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_wfi_idle_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists info s_irq ti tw,
    let sampled := sample_retirement_state s_irq in
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.shouldWakeForInterrupt tt) (sampled, mem) false (sampled, mem) tw.

Section WaitAndPmpReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Theorem scalar_exact_board_wfi_idle_phases_supply_certificate i s mem :
  scalar_exact_board_wfi_idle_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros (Hexit & Htick & info & s_irq & ti & tw & HS & Hwaiting & Hupdate & Hwake).
  split.
  - unfold scalar_exact_board_labelled_memory_csr_mmio_input.
    select_labelled_input scalar_exact_board_labelled_memory_csr_input.
    unfold scalar_exact_board_labelled_memory_csr_input. left. left.
    split; [exact Hexit|]. split.
    { unfold macro_ticks_once. now rewrite Htick. }
    intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun [Hinitial _].
    change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hinitial.
    rewrite Hwaiting in Hinitial. discriminate.
  - exact (sail_scalar_certify_wfi_idle_round_slot16_from_phases 0x80000000 i s mem s_irq
      info ti tw Hexit Htick HS Hwaiting Hupdate Hwake).
Qed.

Definition scalar_exact_board_pmp_csr_or_wait_idle_phases i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_privilege_denied_phases initial_ram disk sectors i s mem \/
  scalar_exact_board_wfi_idle_round_phases i s mem.

Theorem scalar_exact_board_replay_pmp_csr_with_wait_idle_from_phases
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wait_idle_phases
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
  apply (scalar_exact_board_replay_pmp_csr_with_privilege_denied_from_phases
    initial_ram disk sectors inputs boundaries sf memf).
  assert (Htransport : forall start memory xs bs sf' memf',
      sail_macro_schedule handle scalar_exact_board_pmp_csr_or_wait_idle_phases start memory xs bs sf' memf' ->
      sail_macro_schedule handle (scalar_exact_board_pmp_csr_or_privilege_denied_phases initial_ram disk sectors) start memory xs bs sf' memf').
  {
    intros start memory xs bs sf' memf' Hschedule'.
    induction Hschedule' as
      [s mem | s mem i waiting si mi trace schedule rounds last memlast Hphases Hrun Hrest IH].
    - constructor.
    - econstructor; [|exact Hrun|exact IH].
      destruct Hphases as [Hcovered | Hwait].
      + exact Hcovered.
      + left. right. intros _.
        exact (scalar_exact_board_wfi_idle_phases_supply_certificate i s mem Hwait).
  }
  exact (Htransport _ _ _ _ _ _ Hschedule).
Qed.

End WaitAndPmpReplay.
