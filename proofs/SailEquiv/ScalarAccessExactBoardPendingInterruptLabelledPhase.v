(** * Labelled admission for an actual exact-board pending interrupt round *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailScalarPhysicalBus MacroSchedule ClockBridge MachineRegisterEquiv IrqEquivTimerProfile
  ScalarAccessBoardInterruptMacro ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardPmpCsrObservedPhases ScalarAccessAsyncInterruptSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_pending_interrupt_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists pm s_irq s_trap intr priv ti td th,
    let sampled := sample_retirement_state s_irq in
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.dispatchInterrupt (sail_privilege_of pm))
      (sampled, mem) (Some (intr, priv)) (sampled, mem) td /\
    sail_run handle (Sail.handle_interrupt intr priv) (sampled, mem) tt (s_trap, mem) th /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None /\
    Forall scalar_pmp_slot16_event_safe th.

Section InterruptReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Theorem scalar_exact_board_pending_interrupt_phases_supply_certificate i s mem :
  scalar_exact_board_pending_interrupt_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros (Hexit & Htick & pm & s_irq & s_trap & intr & priv & ti & td & th &
    HS & Hactive & Hpriv & Hupdate & Hdispatch & Hhandler & Hactive_final &
    Htrigger_final & Hsafe_handler).
  split.
  - assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
        ST.HART_ACTIVE tt).
    { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
      rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate).
      exact Hactive. }
    assert (Hpriv_sampled : ST.register_lookup sail_priv_reg (sample_retirement_state s_irq) =
        sail_privilege_of pm).
    { rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_priv_reg HS eq_refl eq_refl Hupdate).
      exact Hpriv. }
    rewrite <- Hpriv_sampled in Hdispatch.
    destruct (scalar_sail_run_hart_active_pending_interrupt board mem
      (sample_retirement_state s_irq) (input_step_no i) intr priv td Hdispatch)
      as (tb & Hbody).
    unfold scalar_exact_board_labelled_memory_csr_mmio_input.
    select_labelled_input scalar_exact_board_labelled_memory_csr_input.
    unfold scalar_exact_board_labelled_memory_csr_input. left. left.
    split; [exact Hexit|]. split.
    { unfold macro_ticks_once. now rewrite Htick. }
    intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun Hexecuted.
    pose proof (ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation
      board i s mem s_irq (sample_retirement_state s_irq) mem
      (ST.Step_Pending_Interrupt (intr, priv)) waiting final final_mem ti tb trace
      Hactive Hupdate Hactive_irq Hbody Hrun) as Hpending.
    rewrite <- Hexit in Hexecuted.
    pose proof (sail_macro_observation_unique handle _ _ _ (ST.HART_ACTIVE tt)
      s mem waiting final final_mem trace waiting final final_mem trace Hrun Hrun
      _ _ Hpending Hexecuted) as Hsame.
    pose proof (f_equal smo_raw_step Hsame) as Hstep.
    discriminate Hstep.
  - exact (sail_scalar_certify_pending_interrupt_round_slot16_from_phases
      0x80000000 i s mem s_irq s_trap pm intr priv ti td th Htick HS Hactive Hpriv
      Hupdate Hdispatch Hhandler Hactive_final Htrigger_final Hsafe_handler).
Qed.
End InterruptReplay.
