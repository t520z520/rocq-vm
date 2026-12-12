(** Typed outcomes for the generated software-trap fetch cases. *)
From Stdlib Require Import List ZArith Lia Relations.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSoftwareTrap.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRunInversion.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
Local Notation board := ScalarAccessBoardExactPmaSoftwareTrap.board.
Local Notation handle := ScalarAccessBoardExactPmaSoftwareTrap.handle.
Local Notation board_memory := ScalarAccessBoardExactPmaSoftwareTrap.board_memory.
Local Notation trap_len := ScalarAccessBoardExactPmaSoftwareTrap.trap_len.
Local Notation trap_raw := ScalarAccessBoardExactPmaSoftwareTrap.trap_raw.
Local Notation trap_source := ScalarAccessBoardExactPmaSoftwareTrap.trap_source.
Local Notation trap_exc := ScalarAccessBoardExactPmaSoftwareTrap.trap_exc.
Local Notation trap_value := ScalarAccessBoardExactPmaSoftwareTrap.trap_value.

Theorem scalar_exact_board_software_trap_typed_round_with_fetch `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_software_trap_admissible i s (board_memory sys) ->
  exists sys' h' final trace observation,
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s false
      sys' h' final trace observation /\
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) false final (board_memory sys') trace /\
    exists kind txns tlb ic fetched fetch_trace,
      scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
        (sys_rom sys) (sys_ram sys) txns
        (FetchOk (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic)
        (trap_fetch kind) tlb fetched fetch_trace /\
      Forall scalar_ram_load_store_success txns /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys))
        (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
        (mkHartMacroObservation
          (HTrap false (exception_code (trap_exc kind h)) (trap_value kind h)) txns)
        (apply_trap (set_icache (set_tlb h tlb) ic) false
          (exception_code (trap_exc kind h)) (trap_value kind h)) (sys_ram sys) /\
      h' = apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code (trap_exc kind h)) (trap_value kind h).
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (Hexit & Hticks & Hactive & Hdispatch & kind & actual_fetched & actual_trace & Hactual).
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & Hepc & Hsd & Hmachine & Hvec & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  subst result.
  assert (Hsource_eq : exists ic, source =
    FetchOk (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic).
  { destruct kind; inversion Hagree; subst; eexists; reflexivity. }
  destruct Hsource_eq as (ic & ->).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns (trap_len kind) (trap_raw kind) (Some (trap_source kind)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_software_trap_from_matched_fetch_with_controls sys h s (input_step_no i)
    kind txns tlb ic fetched canonical Hboundary Hwait Hnone Hepc Hsd
    (fun _ => Hmachine) (Hvec (exception_code (trap_exc kind h))) Hmatch Htrace)
    as (final & trace & Hstep & Hrun & Houtcome & Hclock & Hexact & Hcontrols).
  pose proof Hclock as [[Hschedule _ _] _].
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code (trap_exc kind h)) (trap_value kind h)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final).
  { split.
    - eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    - split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache. }
  exists sys', h', final, trace,
    (mkHartMacroObservation (HTrap false (exception_code (trap_exc kind h)) (trap_value kind h)) txns).
  split.
  - constructor.
    + exact Hstep.
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) false trace (HTrap false (exception_code (trap_exc kind h)) (trap_value kind h))).
      now rewrite Hexit.
    + exact Hclock.
    + exact Hinv.
    + exact Hcontrols.
  - split.
    + rewrite Hexit.
      unfold sail_macro_step, sail_macro_program in Hrun |- *.
      destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
        as (intermediate & result & prefix & suffix & Hprefix & Hsuffix & ->).
      eapply sail_run_bind; [exact Hprefix|].
      rewrite (Hticks result). exact Hsuffix.
    + exists kind, txns, tlb, ic, fetched, canonical.
      split; [exact Hmatch|].
      split; [exact Htrace|].
      split; [exact Hstep|reflexivity].
Qed.

(** Preserve the existing compact API as a projection of the richer result. *)
Theorem scalar_exact_board_software_trap_typed_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_software_trap_admissible i s (board_memory sys) ->
  exists sys' h' final trace observation,
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s false
      sys' h' final trace observation /\
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) false final (board_memory sys') trace.
Proof.
  intros Hboundary Hadm.
  destruct (scalar_exact_board_software_trap_typed_round_with_fetch
    initial_ram disk sectors i sys h s Hboundary Hadm)
    as (sys' & h' & final & trace & observation & Hround & Hrun & _).
  eauto.
Qed.
