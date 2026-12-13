(** * Relate ordinary FENCE with full I/O, read and write masks *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus FenceEquiv ScalarAccessBoardFenceRw.

Open Scope Z_scope.

Lemma sail_scalar_execute_ordinary_fence board s mem fm pred succ rs rd :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.FENCE (fm, pred, succ, rs, rd)))
    (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof.
  destruct (sail_execute_FENCE_runs s fm pred succ rs rd) as (trace & Hexecute).
  exists trace.
  eapply (sail_run_embed read_barrier_handler
    (sail_scalar_physical_effects board) (fun state => (state, mem))); [|exact Hexecute].
  intros T effect state result state' Hrun. destruct effect;
    cbn [read_barrier_handler reject_effects] in Hrun; try discriminate;
    inversion Hrun; subst; reflexivity.
Qed.

Definition scalar_fence_iorw_word : word32 := Z_to_bv 32 0x0ff0000f.

Definition scalar_fence_iorw_source : Instr :=
  I_Fence (Z_to_bv 4 0) (Z_to_bv 4 15) (Z_to_bv 4 15).

Definition scalar_fence_iorw_sail : ST.instruction :=
  ST.FENCE (Z_to_bv 4 0, Z_to_bv 4 15, Z_to_bv 4 15, Sail.zreg, Sail.zreg).

Lemma scalar_fence_iorw_decode_source :
  decode32 scalar_fence_iorw_word = Some scalar_fence_iorw_source.
Proof.
  vm_compute. repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal].
Qed.

Lemma scalar_fence_iorw_decode_sail :
  Sail.ext_decode scalar_fence_iorw_word = ST.returnM scalar_fence_iorw_sail.
Proof.
  vm_compute. repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal].
Qed.

Lemma sail_scalar_execute_fence_iorw board s mem :
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute scalar_fence_iorw_sail) (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace.
Proof. exact (sail_scalar_execute_ordinary_fence board s mem _ _ _ _ _). Qed.

Definition scalar_sail_board_fence_iorw_macro_from_fetch `{FloatOps} :=
  scalar_sail_board_fence_macro_from_fetch scalar_fence_iorw_word scalar_fence_iorw_sail
    (Z_to_bv 4 0) (Z_to_bv 4 15) (Z_to_bv 4 15)
    scalar_fence_iorw_decode_sail sail_scalar_execute_fence_iorw.

Definition scalar_sail_board_bare_fence_iorw_macro `{FloatOps} :=
  scalar_sail_board_bare_fence_macro scalar_fence_iorw_word scalar_fence_iorw_sail
    (Z_to_bv 4 0) (Z_to_bv 4 15) (Z_to_bv 4 15)
    ltac:(apply bv_eq; vm_compute; reflexivity)
    scalar_fence_iorw_decode_source scalar_fence_iorw_decode_sail sail_scalar_execute_fence_iorw.
