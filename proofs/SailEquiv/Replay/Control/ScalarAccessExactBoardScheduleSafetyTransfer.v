(** * Transfer a relaxed board invariant at every covered Sail boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledRelaxed.

Open Scope Z_scope.

Section ScheduleSafety.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation boundary := (scalar_exact_board_machine_pmm_boundary initial_ram disk sectors).

Theorem scalar_exact_board_covered_schedule_transfer_invariant
    admissible (source_safe : SysState -> Prop) (sail_safe : ST.regstate -> SailPhysicalMemory -> Prop)
    s mem inputs rounds sf mf sys h :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors admissible ->
  (forall before after, relaxed_sail_board_step board before after ->
    source_safe before -> source_safe after) ->
  (forall state hart regs, boundary state hart regs -> source_safe state ->
    sail_safe regs (memory state)) ->
  source_safe sys ->
  boundary sys h s ->
  mem = memory sys ->
  sail_macro_schedule handle admissible s mem inputs rounds sf mf ->
  forall n, let '(regs, physical) := sail_prefix_endpoint n s mem rounds in
    sail_safe regs physical.
Proof.
  intros Hmatch Hpreserve Htransfer Hsafe Hinitial Hmem Hrun n.
  destruct (scalar_exact_board_source_labelled_replay_with_all_prefixes initial_ram disk sectors
    admissible s mem inputs rounds sf mf Hmatch Hrun sys h Hmem Hinitial)
    as (sysf & hf & observations & _ & _ & Hprefix).
  specialize (Hprefix n).
  destruct (sail_prefix_endpoint n s mem rounds) as [regs physical].
  destruct Hprefix as (sysp & hp & Hsource & Hboundary & ->).
  apply (Htransfer sysp hp regs Hboundary).
  pose proof Hsource as Hreachable.
  apply scalar_exact_board_source_labelled_schedule_in_relaxed_board in Hreachable.
  clear -Hpreserve Hsafe Hreachable.
  revert Hsafe.
  induction Hreachable; intros Hsafe.
  - eapply Hpreserve; eassumption.
  - exact Hsafe.
  - eauto.
Qed.
End ScheduleSafety.
