(** * Ordered reset replay with typed xRET and certified MMIO rounds *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessExactBoardPmpCsrWithMretReplay ScalarAccessExactBoardPmpCsrWithXretReplay.

Open Scope Z_scope.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.
Local Definition typed_label :=
  ScalarAccessExactBoardPmpCsrWithMretReplay.labelled_input initial_ram disk sectors.
Definition scalar_exact_board_xret_or_certified_mmio_phases
    (extra : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem : Prop :=
  scalar_exact_board_pmp_csr_or_xret_phases initial_ram disk sectors i s mem \/
  (extra i s mem /\ scalar_pmp_slot16_round_safe 0x80000000 i s mem).

Theorem scalar_exact_board_replay_xret_or_certified_mmio_from_reset
    extra inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors extra ->
  sail_macro_schedule handle (scalar_exact_board_xret_or_certified_mmio_phases extra)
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
  intros sys0 h0 s0 Hmatcher Hschedule.
  apply (scalar_exact_board_replay_mmio_from_reset_with_certified_matcher initial_ram disk sectors
    (fun i s mem => typed_label i s mem \/ extra i s mem) inputs boundaries sf memf).
  - apply scalar_exact_board_mmio_trace_matcher_union.
    + exact (ScalarAccessExactBoardPmpCsrWithMretReplay.scalar_exact_board_pmp_csr_or_mret_matcher
        initial_ram disk sectors).
    + exact Hmatcher.
  - eapply scalar_exact_board_strengthen_mmio_certificates; [|exact Hschedule].
    intros i s mem Hslot [Hxret | (Htranslated & Hsafe)].
    + destruct (scalar_exact_board_pmp_csr_or_xret_phases_supply_certificate
        initial_ram disk sectors i s mem Hslot Hxret) as (Hlabel & Hsafe).
      exact (conj (or_introl Hlabel) Hsafe).
    + exact (conj (or_intror Htranslated) Hsafe).
Qed.

End Replay.
