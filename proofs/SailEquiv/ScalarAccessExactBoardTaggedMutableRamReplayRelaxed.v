(** Relativize a tagged, mutable-RAM Sail replay to the existing relaxed
    source trace, retaining the per-round typed observations and MMIO labels. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM CLINT Interface.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace.

Import ListNotations.
Open Scope Z_scope.

Section TaggedMutableReplayRelaxed.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition board_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Variable Tag : Type.
Variable tag_admissible : Tag -> macro_input -> ST.regstate -> SailPhysicalMemory -> Prop.

Theorem replay_tagged_mutable_schedule_relaxed
    (Hproviders : forall tag,
      scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
        (fun i s mem => tag_admissible tag i s mem))
    s mem tagged boundaries sf memf :
  tagged_sail_macro_schedule Tag tag_admissible
    s mem tagged boundaries sf memf ->
  forall sys h, mem = board_memory sys -> boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      sys h s (map snd tagged) boundaries observations sysf hf /\
    scalar_exact_board_ram_relaxed_trace_schedule sys h
      (map (fun observation =>
        (observation, board_mmio_trace board (macro_bus_trace observation))) observations)
      sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\
    memf = board_memory sysf.
Proof.
  intros Hschedule sys h Hmem Hboundary Hpmm.
  destruct (replay_tagged_mutable_schedule initial_ram disk sectors
    Tag tag_admissible Hproviders s mem tagged boundaries sf memf
    Hschedule sys h Hmem Hboundary Hpmm)
    as (sysf & hf & observations & Hexact & Hfinal & Hpmmf & Hmemf).
  exists sysf, hf, observations. split; [exact Hexact|].
  split.
  - eapply scalar_exact_board_ram_outcome_schedule_has_relaxed_trace.
    exact Hexact.
  - exact (conj Hfinal (conj Hpmmf Hmemf)).
Qed.

End TaggedMutableReplayRelaxed.
