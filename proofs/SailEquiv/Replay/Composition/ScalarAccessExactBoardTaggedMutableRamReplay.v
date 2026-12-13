(** Generic tagged-provider adapter for exact-board schedules with mutable
    RAM.  Instruction-specific proof modules provide one typed round matcher
    per tag; this file only forgets tags and invokes the shared replay. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.

Import ListNotations.
Open Scope Z_scope.

Section TaggedMutableReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Variable Tag : Type.
Variable tag_admissible : Tag -> macro_input -> ST.regstate -> SailPhysicalMemory -> Prop.

Inductive tagged_sail_macro_schedule :
    ST.regstate -> SailPhysicalMemory -> list (Tag * macro_input) ->
    list (bool * ST.regstate * SailPhysicalMemory * list SailEvent) ->
    ST.regstate -> SailPhysicalMemory -> Prop :=
| TaggedScheduleDone s mem :
    tagged_sail_macro_schedule s mem [] [] s mem
| TaggedScheduleNext s mem tag i waiting s1 mem1 trace rest boundaries sf memf :
    tag_admissible tag i s mem ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting s1 mem1 trace ->
    tagged_sail_macro_schedule s1 mem1 rest boundaries sf memf ->
    tagged_sail_macro_schedule s mem ((tag, i) :: rest)
      ((waiting, s1, mem1, trace) :: boundaries) sf memf.

Definition forget_tag_admissible (i : macro_input) (s : ST.regstate)
    (mem : SailPhysicalMemory) : Prop :=
  exists tag, tag_admissible tag i s mem.

Lemma tagged_schedule_forget s mem tagged boundaries sf memf :
  tagged_sail_macro_schedule s mem tagged boundaries sf memf ->
  sail_macro_schedule handle forget_tag_admissible s mem
    (map snd tagged) boundaries sf memf.
Proof.
  intro Hschedule.
  induction Hschedule as
    [s0 mem0
    | s0 mem0 tag i waiting s1 mem1 trace rest boundaries sf memf
      Hadmit Hrun Hrest IH].
  - constructor.
  - cbn. eapply SailScheduleNext.
    + exists tag. exact Hadmit.
    + exact Hrun.
    + exact IH.
Qed.

(** A provider for each tag may be a load/store observer, an ALU/fence
    exact round, or any other checked instruction family.  Since its result
    is the shared typed round record, family-specific proof bodies stay out
    of the schedule induction. *)
Theorem replay_tagged_mutable_schedule
    (Hproviders : forall tag,
      scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
        (fun i s mem => tag_admissible tag i s mem))
    s mem tagged boundaries sf memf :
  tagged_sail_macro_schedule s mem tagged boundaries sf memf ->
  forall sys h, mem = board_memory sys -> boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      sys h s (map snd tagged) boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\
    memf = board_memory sysf.
Proof.
  intros Hschedule sys h Hmem Hboundary Hpmm.
  assert (Hmatcher : scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
      forget_tag_admissible).
  { intros i sys0 h0 s0 waiting s1 mem1 trace Hb Hpmm0 [tag Hadmit] Hrun.
    exact (Hproviders tag i sys0 h0 s0 waiting s1 mem1 trace
      Hb Hpmm0 Hadmit Hrun). }
  eapply scalar_exact_board_replay_ram_outcome_schedule.
  - exact Hmatcher.
  - apply tagged_schedule_forget. exact Hschedule.
  - exact Hmem.
  - exact Hboundary.
  - exact Hpmm.
Qed.

End TaggedMutableReplay.
