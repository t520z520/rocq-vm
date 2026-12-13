(** * Ordered exact reset replay with invariant-dependent round certificates *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement ScheduledOutcomeUniqueness DirectRelaxedBoard ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Open Scope Z_scope.

Section CertifiedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Theorem scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_round_certificates inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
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
  destruct (scalar_exact_board_schedule_from_reset_with_slot16_round_certificates
    0x80000000 _ _ _ _ _ _ Hschedule) as (Hinputs & Hsafe & Hslot).
  destruct (scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset
    initial_ram disk sectors inputs boundaries sf memf Hinputs)
    as (sysf & hf & observations & Hsteps & Houtcomes & Hrelaxed & Hboundary & Hmem).
  exists sysf, hf, observations.
  exact (conj Hsteps (conj Houtcomes (conj Hrelaxed (conj Hboundary (conj Hmem (conj Hsafe Hslot)))))).
Qed.

End CertifiedReplay.
