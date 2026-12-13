(** * Scalar memory operations return the PMA fault before touching memory *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_pma_fault_checks_pmp {S} (handle : effect_handler_on S)
    addr width access pbmt priv res start checked last pma_fault pmp_fault pma_trace pmp_trace :
  sail_run handle (Sail.pmaCheck addr width access pbmt res)
    start (Values.Err pma_fault) checked pma_trace ->
  sail_run handle (Sail.pmpCheck addr width access priv)
    checked pmp_fault last pmp_trace ->
  sail_run handle (Sail.check_pma_with_pmp_priority access pbmt priv addr width res)
    start (Values.Err (match pmp_fault with Some fault => fault | None => pma_fault end))
    last (pma_trace ++ pmp_trace).
Proof.
  intros Hpma Hpmp.
  rewrite <- (app_nil_r pmp_trace).
  unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind; [exact Hpma |].
  eapply sail_run_bind; [exact Hpmp | destruct pmp_fault; constructor].
Qed.

Local Lemma scalar_physical_rejects_extra cfg T (e : ST.exception)
    (state : ST.regstate * SailPhysicalMemory) :
  sail_scalar_physical_effects cfg T (SI.ExtraOutcome e) state = None.
Proof.
  now cbn [sail_scalar_physical_effects sail_physical_effects with_registers_and_bus].
Qed.

(** A denial at PMA/PMP priority returns the same physical exception and stops
    before the data-read loop. The checker run's trace and state are preserved
    exactly, for every scalar byte width. *)
Theorem sail_checked_scalar_load_pma_fault cfg priv addr width s mem e s' mem' tr :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv
      addr width false) (s, mem) (Values.Err e) (s', mem') tr ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.checked_mem_read (ST.Load ST.Data) ST.PBMT_PMA priv addr width
      false false false false)
    (s, mem) (Values.Err (addr, e)) (s', mem') tr.
Proof.
  intro Hcheck. rewrite <- (app_nil_r tr).
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch.
  - apply scalar_physical_rejects_extra.
  - exact Hcheck.
  - constructor.
Qed.

Theorem sail_scalar_store_pma_fault cfg priv addr width s mem e s' mem' tr :
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv
      addr width false) (s, mem) (Values.Err e) (s', mem') tr ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.mem_write_ea addr width priv (ST.Store ST.Data) ST.PBMT_PMA
      false false false)
    (s, mem) (Values.Err (addr, e)) (s', mem') tr.
Proof.
  intro Hcheck. rewrite <- (app_nil_r tr).
  unfold Sail.mem_write_ea.
  eapply run_lift_then_catch.
  - apply scalar_physical_rejects_extra.
  - exact Hcheck.
  - constructor.
Qed.
