(** * PMP address CSR traces leave the backing configuration slot untouched *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  PmpEquivTor ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrIndexedCsr
  ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma pmpaddr_read_safe fallback s index :
  exists trace, sail_run (with_registers fallback) (Sail.pmpReadAddrReg index)
    s (sail_pmpaddr s index) s trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  unfold Sail.pmpReadAddrReg, sail_pmpaddr.
  eexists. split.
  - econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor.
  - repeat constructor.
Qed.

Local Lemma pmpaddr_write_safe fallback s index value :
  0 <= index < 16 ->
  exists trace, sail_run (with_registers fallback) (Sail.pmpWriteAddrReg index value)
    s tt (scalar_sail_pmpaddr_write_state s index value) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hrange.
  unfold Sail.pmpWriteAddrReg.
  assert (Hactive : (index <? Sail.sys_pmp_usable_count) = true)
    by (apply Z.ltb_lt; exact (proj2 Hrange)).
  assert (Hnext : (index + 1 <? 64) = true) by (apply Z.ltb_lt; lia).
  rewrite Hactive.
  unfold scalar_sail_pmpaddr_write_state, scalar_sail_pmpaddr_write_value, sail_pmpcfg, sail_pmpaddr.
  eexists. split.
  - econstructor; [reflexivity |]. cbn beta.
    econstructor; [reflexivity |]. cbn beta.
    rewrite Hnext. econstructor; [reflexivity |]. cbn beta.
    econstructor; [reflexivity |]. cbn beta.
    econstructor; [reflexivity | constructor].
  - repeat constructor.
Qed.

Theorem sail_pmpaddr_indexed_csr_read_slot16_safe_trace fallback s index result final trace :
  (index < 16)%nat ->
  sail_run (with_registers fallback) (Sail.read_CSR (scalar_pmpaddr_indexed_csr index))
    s result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hindex Hrun.
  rewrite sail_pmpaddr_indexed_csr_read_program in Hrun by exact Hindex.
  destruct (pmpaddr_read_safe fallback s (Z.of_nat index)) as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  exact Hsafe.
Qed.

Theorem sail_pmpaddr_indexed_csr_write_slot16_safe_trace fallback s index value result final trace :
  (index < 16)%nat ->
  sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpaddr_indexed_csr index) value)
    s result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hindex Hrun.
  rewrite sail_pmpaddr_indexed_csr_write_program in Hrun by exact Hindex.
  destruct (pmpaddr_write_safe fallback s (Z.of_nat index) value ltac:(lia))
    as (written & Hwrite & Hsafe_write).
  set (changed := scalar_sail_pmpaddr_write_state s (Z.of_nat index) value).
  fold changed in Hwrite.
  destruct (pmpaddr_read_safe fallback changed (Z.of_nat index))
    as (readback & Hread & Hsafe_read).
  assert (Hexpected : sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.pmpWriteAddrReg (Z.of_nat index) value) (fun _ =>
      ST.Defs.bind (Sail.pmpReadAddrReg (Z.of_nat index)) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback))))
    s (@Values.Ok word64 unit (sail_pmpaddr changed (Z.of_nat index))) changed
    (written ++ (readback ++ []))).
  { eapply sail_run_bind; [exact Hwrite|].
    eapply sail_run_bind; [exact Hread|constructor]. }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & _ & ->).
  apply Forall_app. split; [exact Hsafe_write|].
  apply Forall_app. split; [exact Hsafe_read|constructor].
Qed.
