(** * Preserve the actual Sail read/write barrier for the full I/O fence *)
From Stdlib Require Import List Logic.FunctionalExtensionality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardFenceRw ScalarAccessBoardFenceIorw.

Lemma sail_scalar_execute_fence_iorw_barrier board s mem :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute scalar_fence_iorw_sail)
    (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace /\
    In (SI.IEvent (SI.Barrier ST.Barrier_RISCV_rw_rw) tt) trace.
Proof.
  assert (Hsame : Sail.execute scalar_fence_iorw_sail = Sail.execute scalar_fence_rw_sail).
  { cbv beta iota delta [scalar_fence_iorw_sail scalar_fence_rw_sail Sail.execute].
    unfold Sail.execute_FENCE.
    f_equal. apply functional_extensionality. intros []; vm_compute; reflexivity. }
  rewrite Hsame. exact (sail_scalar_execute_fence_rw board s mem).
Qed.
