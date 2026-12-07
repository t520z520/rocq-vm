(** * Generated machine-mode CSR body rejects the configured mseccfg access *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailRunDeterminism ClockBridge.

Open Scope Z_scope.

Local Definition mseccfg_address : mword 12 := Z_to_bv 12 0x747.

Lemma sail_board_mseccfg_machine_check_illegal access :
  Sail.check_CSR_result mseccfg_address ST.Machine access =
  ST.returnM (ST.CSR_Illegal tt).
Proof. destruct access; unfold mseccfg_address; vm_compute; reflexivity. Qed.

Theorem sail_board_do_mseccfg_machine_illegal fallback s src rd op access :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.doCSR mseccfg_address src rd op access) s
    (ST.Illegal_Instruction tt) s trace.
Proof.
  intro Hpriv. unfold Sail.doCSR.
  eapply bind_exists with (v := ST.Machine) (s1 := s).
  - destruct (read_reg_runs fallback s sail_priv_reg) as (trace & Hread).
    exists trace. now rewrite Hpriv in Hread.
  - cbn beta. rewrite sail_board_mseccfg_machine_check_illegal.
    apply return_runs.
Qed.

Corollary sail_board_do_mseccfg_machine_illegal_exact
    fallback s src rd op access result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run (with_registers fallback) (Sail.doCSR mseccfg_address src rd op access)
    s result final trace ->
  result = ST.Illegal_Instruction tt /\ final = s.
Proof.
  intros Hpriv Hrun.
  destruct (sail_board_do_mseccfg_machine_illegal fallback s src rd op access Hpriv)
    as (expected_trace & Hexpected).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected)
    as (Hresult & Hstate & _).
  exact (conj Hresult Hstate).
Qed.
