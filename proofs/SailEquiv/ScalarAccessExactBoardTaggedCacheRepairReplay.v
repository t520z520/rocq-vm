(** Mixed Sail schedules with an explicit cache repair between rounds. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardTaggedMutableRamReplay.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCacheRepairableSchedule.

Open Scope Z_scope.

Section TaggedRepairReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Variable Tag : Type.
Variable admission : Tag -> macro_input -> ST.regstate -> SailPhysicalMemory -> Prop.

Theorem replay_tagged_cache_repairable_schedule
    (providers : forall tag,
      scalar_exact_board_cache_repairable_matcher initial_ram disk sectors (admission tag))
    s mem tagged boundaries sf memf :
  tagged_sail_macro_schedule Tag admission s mem tagged boundaries sf memf ->
  forall sys h,
    mem = board_memory sys ->
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    exists sysf hf observations,
      scalar_exact_board_cache_repairable_schedule initial_ram disk sectors
        sys h s (map snd tagged) boundaries observations sysf hf /\
      boundary sysf hf sf /\
      scalar_pmm_disabled sf PrivM /\
      memf = board_memory sysf /\
      clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf.
Proof.
  intros Hschedule sys h Hmem Hboundary Hpmm.
  refine (scalar_exact_board_replay_cache_repairable_schedule initial_ram disk sectors
    (forget_tag_admissible Tag admission)
    s mem (map snd tagged) boundaries sf memf _ _ sys h Hmem Hboundary Hpmm).
  - intros i sys0 h0 s0 waiting s1 mem1 trace Hinv Hpmm0 [tag Hadmit] Hrun.
    exact (providers tag i sys0 h0 s0 waiting s1 mem1 trace Hinv Hpmm0 Hadmit Hrun).
  - exact (tagged_schedule_forget Tag admission s mem tagged boundaries sf memf Hschedule).
Qed.

End TaggedRepairReplay.
