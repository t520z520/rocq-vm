(** * Register-sampled source replay with arbitrary exit-wait inputs on active rounds *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement BoardMmioTrace
  ScalarAccessBoardExactPmaClockedSourceSchedule ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardRegisterInput ScalarAccessExactBoardRegisterReplay
  ScalarAccessExactBoardRelaxedTraceReplay ScalarAccessExactBoardRegisterReplaySynchronized
  ScalarAccessActiveExitWait ScalarAccessUpdateMip IrqEquivUpdateFull ScalarAccessBoardExactPmaBoundary
  SailMacroTickResult.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Section RegisterActiveExit.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Notation boundary := (scalar_exact_board_clocked_replay_boundary initial_ram disk sectors).

Definition scalar_exact_board_register_active_exit_result_tick_case
    (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem :=
  (forall waiting si mi trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting si mi trace -> input_tick i waiting = true) /\
  admissible (scalar_exact_board_register_input s (input_step_no i)) s mem /\
  (input_exit_wait i = false \/
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).

Theorem scalar_exact_board_match_active_exit_register_schedule_with_result_tick admissible
    s mem inputs rounds sf mf :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  sail_macro_schedule handle (scalar_exact_board_register_active_exit_result_tick_case admissible)
    s mem inputs rounds sf mf ->
  forall src, boundary src s mem ->
  exists dst observations,
    scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
      src s mem inputs rounds observations dst sf mf.
Proof.
  intro Hmatch.
  induction 1 as [s mem |
    s mem i waiting si mi trace inputs rounds sf mf [Htick [Hadmit Hexit]] Hrun Hrest IH];
    intros [sys h] [Hboundary Hmemory].
  - exists (sys, h), []. constructor. exact (conj Hboundary Hmemory).
  - change (mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) in Hmemory.
    subst mem.
    pose proof (scalar_exact_board_clocked_case_from_registers initial_ram disk sectors
      admissible (scalar_exact_board_register_input s (input_step_no i)) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) Hadmit eq_refl) as [_ Hinput].
    pose proof (Hinput (sys, h) (conj Hboundary eq_refl)) as Hclock.
    assert (Hexit_dispatch : input_exit_wait i = false \/
      exists sampled sampled_mem prefix,
        sail_run handle sail_try_step_status_prefix
          (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          (ST.HART_ACTIVE tt) (sampled, sampled_mem) prefix).
    { destruct Hexit as [Hexit | Hactive]; [now left|right].
      pose proof Hboundary as ((Hreach & Hcache & Hrelated) & Hpmm).
      destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s
        (input_step_no i) (input_exit_wait i) Hrelated) as ((irq_trace & Hirq) & _).
      assert (Hupdated : ST.register_lookup SailPostlude.sail_hart_state_reg
        (sail_mip_before_callback s) = ST.HART_ACTIVE tt).
      { now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
      destruct (sail_scalar_active_status_prefix board s
        (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (sail_mip_before_callback s) _ irq_trace Hirq Hupdated) as (prefix & Hprefix).
      do 3 eexists. exact Hprefix. }
    assert (Hcanonical_run :
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting si mi trace).
    { assert (Hactual_tick : input_tick i waiting = true).
      { eapply Htick. exact Hrun. }
      pose proof (sail_macro_step_preserves_policy_at_result handle (input_step_no i)
        (input_exit_wait i) (input_tick i) (fun _ => true) s
        (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        waiting si mi trace Hactual_tick Hrun) as Hclocked_run.
      destruct Hexit_dispatch as [Hfalse | (sampled & sampled_mem & prefix & Hactive)].
      - now rewrite Hfalse in Hclocked_run.
      - eapply sail_macro_active_exit_wait_irrelevant; [exact Hactive|exact Hclocked_run]. }
    destruct (Hmatch (scalar_exact_board_register_input s (input_step_no i))
      sys h s waiting si mi trace Hboundary Hadmit Hcanonical_run)
      as (sysi & hi & obs & Hnext_mem & Hnext_boundary & Hsource & Hobs).
    destruct (IH (sysi, hi) (conj Hnext_boundary Hnext_mem)) as (dst & observations & Htail).
    exists dst, ((obs, board_mmio_trace board (macro_bus_trace obs)) :: observations).
    eapply ScalarRegisterScheduleNext with (next := (sysi, hi)).
    + exact (conj Hboundary eq_refl).
    + exact Hrun.
    + split; [exact Hclock|].
      exists obs. exact (conj eq_refl Hsource).
    + exact (scalar_exact_board_source_round_has_relaxed_trace _ _ _ _ _ Hsource).
    + destruct Hexit_dispatch as [Hfalse | (sampled & sampled_mem & prefix & Hactive)].
      * now rewrite Hfalse.
      * eapply sail_macro_active_hart_outcome_exit_wait_irrelevant; eassumption.
    + exact Htail.
Qed.

End RegisterActiveExit.
