(** Mixed generated/observed typed rounds over mutable RAM. The certificate
    carries a tag at each input; the existing tagged replay forgets the tags
    and threads the updated Sail memory through the exact outcome schedule. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import MacroSchedule ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaGeneratedTypedMatcher.

Open Scope Z_scope.

Section MixedGeneratedObservedSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Context (observed_admission : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop).
Context (observed_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors observed_admission).

Inductive mixed_ram_round_tag :=
| GeneratedExactRound
| ObservedRamRound.

Definition mixed_ram_round_admission (tag : mixed_ram_round_tag)
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  match tag with
  | GeneratedExactRound =>
      scalar_exact_board_generated_typed_round_admission initial_ram disk sectors i s mem
  | ObservedRamRound =>
      observed_admission i s mem
  end.

(** A mixed certificate records, at every head, whether the generated exact
    round provider or the real observed-RAM admission proves that Sail input.
    The tail schedule starts from each head's resulting state and RAM. *)
Definition mixed_ram_schedule_certificate
    (s : ST.regstate) (mem : SailPhysicalMemory)
    (tagged : list (mixed_ram_round_tag * macro_input))
    (boundaries : list (bool * ST.regstate * SailPhysicalMemory * list SailEvent))
    (sf : ST.regstate) (memf : SailPhysicalMemory) : Prop :=
  tagged_sail_macro_schedule mixed_ram_round_tag mixed_ram_round_admission
    s mem tagged boundaries sf memf.

Theorem replay_mixed_generated_observed_ram_schedule
    s mem tagged boundaries sf memf :
  mixed_ram_schedule_certificate s mem tagged boundaries sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    scalar_pmm_disabled s PrivM ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      sys h s (map snd tagged) boundaries observations sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\
    memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros Hcert sys h Hmem Hboundary Hpmm.
  refine (replay_tagged_mutable_schedule initial_ram disk sectors
    mixed_ram_round_tag mixed_ram_round_admission _ s mem tagged boundaries sf memf
    Hcert sys h Hmem Hboundary Hpmm).
  - intros tag i sys0 h0 s0 waiting s1 mem1 trace Hboundary0 Hpmm0 Hadmit Hrun.
    destruct tag.
    + exact (scalar_exact_board_generated_typed_round_admission_matcher
        initial_ram disk sectors i s0 (mkSailPhysicalMemory (sys_rom sys0) (sys_ram sys0))
        Hadmit sys0 h0 waiting s1 mem1 trace eq_refl Hboundary0 Hpmm0 Hrun).
    + exact (observed_matcher i sys0 h0 s0 waiting s1 mem1 trace
        Hboundary0 Hpmm0 Hadmit Hrun).
Qed.

End MixedGeneratedObservedSchedule.
