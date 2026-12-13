(** * Finite exact-PMA schedules of active instruction fetch traps *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailRunBindInversion SailPhysicalBus SailScalarPhysicalBus
  ClockBridge HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  IrqEquivSourceMipBridge IrqEquivSelect SailBoardInputs
  MacroSchedule RamWriteAdapter SeqMacroOutcome BoundaryOutcomeAgreement ICacheBoundary
  ScalarAccessSampledNoIrq ScalarAccessNoIrqDispatch ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  DirectRelaxedBoard ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_fetch_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists ctx fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) fetched trace).

Definition scalar_exact_board_fetch_fault_invariant `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Definition scalar_exact_board_fetch_fault_round `{FloatOps}
    i sys h s waiting final trace sys' h' : Prop :=
  scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
  exists txns exc fva tlb',
    let outcome := HTrap false (exception_code exc) fva in
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation outcome txns) h' (sys_ram sys') /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace outcome.

Local Lemma scalar_exact_board_source_no_irq sys h s :
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None.
Proof.
  intros mem sampled Hboundary [trace Hnone].
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & Hmip & Hmask & Hhart & _ & _ & _ & Hmisa).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
  { change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. reflexivity. }
  assert (Hmask_sampled : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hmask. }
  assert (Hmip_sampled : source_sail_mip_boundary (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) sampled).
  { unfold sampled. now apply scalar_sample_retirement_mip_boundary. }
  destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) Hhart HS Hmip_sampled Hmask_sampled) as (expected & Hdispatch).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hdispatch Hnone) as (Hresult & _ & _).
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys))); [discriminate Hresult|reflexivity].
Qed.

Local Lemma scalar_exact_board_use_fixed_clock i s b waiting final final_mem trace :
  input_exit_wait i = false ->
  macro_ticks_once i ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s b waiting final final_mem trace ->
  sail_macro_step handle (input_step_no i) false (fun _ => true)
    s b waiting final final_mem trace.
Proof.
  intros Hexit Htick Hrun. rewrite Hexit in Hrun.
  unfold sail_macro_step, sail_macro_program in *.
  apply sail_run_bind_decompose in Hrun.
  destruct Hrun as (result & middle & before & after & Hmain & Hclock & ->).
  eapply sail_run_bind; [exact Hmain|]. now rewrite Htick in Hclock.
Qed.

Lemma scalar_exact_board_silent_steps_reachable `{FloatOps} sys sys' :
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys sys'.
Proof.
  induction 1 as [before after Hstep | before | before middle after _ IHleft _ IHright].
  - apply rt_step. now exists EvSilent.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Theorem scalar_exact_board_match_fetch_fault_round_with_controls `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_fetch_fault_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    scalar_exact_board_fetch_fault_round i sys h s waiting final trace sys' h' /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (Hexit & Htick & Hactive & Hdispatch & ctx & fetched & fetch_trace & Hfetch) Hrun.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (scalar_exact_board_source_no_irq sys h s Hboundary Hdispatch) as Hnone.
  pose proof (scalar_exact_board_use_fixed_clock i s (board_memory sys) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_replay_actual_fetch_fault_macro_with_controls initial_ram disk sectors sys h s
    (input_step_no i) ctx fetched fetch_trace waiting final final_mem trace
    Hreach Hboundary Hwait Hnone Hcoherent Hfetch Hfixed)
    as (Hwaiting & Hmem & txns & exc & exception & fva & tlb'
      & Hkind & Hctx & Hsource & Hmain & Houtcome & Hclocked & Hboundary' & Hcontrols).
  set (htrap := apply_trap (set_tlb h tlb') false (exception_code exc) fva).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists sys_final, htrap.
  split.
  - split; [exact Hclocked|]. exists txns, exc, fva, tlb'.
    split; [exact Hsource|]. split; [exact Hmain|].
    now rewrite Hexit, Hwaiting.
  - split; [|exact (conj Hmem Hcontrols)].
    split.
    + eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
        (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclocked)).
    + split; [|exact Hboundary'].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap.
      destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. exact Hcoherent.
Qed.

Theorem scalar_exact_board_match_fetch_fault_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_fetch_fault_admissible i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    scalar_exact_board_fetch_fault_round i sys h s waiting final trace sys' h' /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hinvariant Hadmissible Hrun.
  destruct (scalar_exact_board_match_fetch_fault_round_with_controls initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmissible Hrun)
    as (sys' & h' & Hround & Hnext & Hmem & _).
  exists sys', h'. exact (conj Hround (conj Hnext Hmem)).
Qed.

Section FaultSchedules.
Context `{FloatOps}.

Inductive scalar_exact_board_realizes_fetch_fault_schedule :
    SysState -> HartState -> ST.regstate ->
    list macro_input -> list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    SysState -> HartState -> Prop :=
| ScalarExactFetchFaultScheduleDone sys h s :
    scalar_exact_board_realizes_fetch_fault_schedule sys h s [] [] sys h
| ScalarExactFetchFaultScheduleNext sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf :
    scalar_exact_board_fetch_fault_round i sys h s waiting s1 trace sys1 h1 ->
    scalar_exact_board_realizes_fetch_fault_schedule sys1 h1 s1 inputs boundaries sysf hf ->
    scalar_exact_board_realizes_fetch_fault_schedule sys h s (i :: inputs)
      ((waiting, s1, board_memory sys1, trace) :: boundaries) sysf hf.

Theorem scalar_exact_board_replay_fetch_fault_schedule
    initial_ram disk sectors s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_fetch_fault_admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    exists sysf hf,
      scalar_exact_board_realizes_fetch_fault_schedule sys h s inputs boundaries sysf hf /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      memf = board_memory sysf.
Proof.
  induction 1 as [s mem | s mem i waiting s1 mem1 trace inputs boundaries sf memf
    Hadmissible Hrun Htail IH]; intros sys h Hmem Hinvariant.
  - exists sys, h. split; [constructor|now split].
  - subst mem.
    destruct (scalar_exact_board_match_fetch_fault_round initial_ram disk sectors
      i sys h s waiting s1 mem1 trace Hinvariant Hadmissible Hrun)
      as (sys1 & h1 & Hround & Hins & Hmem1).
    destruct (IH sys1 h1 Hmem1 Hins) as (sysf & hf & Hsource & Hfinal & Hfinal_mem).
    exists sysf, hf. split; [|now split].
    rewrite Hmem1. now apply ScalarExactFetchFaultScheduleNext with (h1 := h1).
Qed.

Theorem scalar_exact_board_replay_fetch_fault_schedule_from_reset
    initial_ram disk sectors inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_fetch_fault_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_exact_board_realizes_fetch_fault_schedule sys0 h0 s0 inputs boundaries sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_fetch_fault_schedule initial_ram disk sectors
    s0 (board_memory sys0) inputs boundaries sf memf Hschedule sys0 h0 eq_refl).
  split; [apply rt_refl|].
  split; [apply icache_byte_matches_ram_empty|].
  apply scalar_exact_board_boundary_from_reset. lia.
Qed.

Theorem scalar_exact_board_fetch_fault_schedule_relaxed sys h s inputs boundaries sysf hf :
  scalar_exact_board_realizes_fetch_fault_schedule sys h s inputs boundaries sysf hf ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace inputs boundaries sysf hf
    Hround _ IH].
  - apply rt_refl.
  - destruct Hround as (Hclocked & _).
    destruct Hclocked as [[Hsource _ _] _].
    eapply rt_trans; [|exact IH].
    apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hsource].
Qed.

End FaultSchedules.
