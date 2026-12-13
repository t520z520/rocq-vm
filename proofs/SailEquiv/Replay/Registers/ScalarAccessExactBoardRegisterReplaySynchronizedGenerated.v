(** * Recover the generated schedule and its indexed endpoints from synchronization *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  RamWriteAdapter MacroSchedule ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessExactBoardRegisterReplaySynchronized.

Open Scope Z_scope.

Lemma sail_prefix_endpoint_after_index {B} (n : nat) s (mem : B)
    (rounds : list (bool * ST.regstate * B * list SailEvent)) waiting si mi trace :
  nth_error rounds n = Some (waiting, si, mi, trace) ->
  sail_prefix_endpoint (S n) s mem rounds = (si, mi).
Proof.
  revert s mem rounds.
  induction n as [|n IH]; intros s mem [|[[[w sf] mf] tf] tail] Hindex;
    cbn in Hindex |- *; try discriminate.
  - now inversion Hindex.
  - exact (IH sf mf tail Hindex).
Qed.

Theorem scalar_exact_board_synchronized_register_schedule_generated_run `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) sectors
    src s mem inputs rounds observations dst sf mf :
  scalar_exact_board_synchronized_register_schedule initial_ram disk sectors
    src s mem inputs rounds observations dst sf mf ->
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (fun _ _ _ => True) s mem inputs rounds sf mf.
Proof.
  induction 1.
  - constructor.
  - econstructor; [exact I|eassumption|assumption].
Qed.
