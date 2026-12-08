(** * Split a single synchronized replay at its actual Sail boundary *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ScalarAccessBoardExactPmaSourceLabelledPrefixSafety
  ScalarAccessExactBoardRegisterReplaySynchronized.

Section SynchronizedRegisterCut.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Notation synchronized := (scalar_exact_board_synchronized_register_schedule initial_ram disk sectors).

Theorem scalar_exact_board_synchronized_register_schedule_cut
    src s mem inputs rounds observations dst sf mf :
  synchronized src s mem inputs rounds observations dst sf mf ->
  forall n,
  let '(sp, mp) := sail_prefix_endpoint n s mem rounds in
  exists middle,
    synchronized src s mem
      (firstn n inputs) (firstn n rounds) (firstn n observations) middle sp mp /\
    synchronized middle sp mp
      (skipn n inputs) (skipn n rounds) (skipn n observations) dst sf mf.
Proof.
  intro Hschedule.
  induction Hschedule as [src s mem Hrelated |
    src s mem i waiting si mi trace obs next inputs rounds observations dst sf mf
    Hrelated Hrun Hsource Hrelaxed Hlabel Hrest IH].
  - intros [|n]; exists src; split; now constructor.
  - intros [|n].
    + exists src. split; [now constructor|].
      econstructor; eassumption.
    + specialize (IH n). cbn.
      destruct (sail_prefix_endpoint n si mi rounds) as [sp mp].
      destruct IH as (middle & Hprefix & Hsuffix).
      exists middle. split; [|exact Hsuffix].
      eapply ScalarRegisterScheduleNext with (next := next); eassumption.
Qed.
End SynchronizedRegisterCut.
