
(** * The first unusable PMP configuration slot remains non-locking *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  CsrEquiv_PlainRw PmpEquivTor ActualResetRHart ScalarAccessBoardInitialBare
  ScalarAccessBoardInitialBoundary ScalarAccessBoardExactPma
  ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrWrite.

Open Scope Z_scope.

Definition scalar_pmp_slot16_not_tor_locked (s : ST.regstate) : Prop :=
  Sail.pmpTORLocked (sail_pmpcfg s 16) = false.

Lemma scalar_pmp_slot16_not_tor_locked_actual_reset :
  scalar_pmp_slot16_not_tor_locked ActualResetRHart.actual_reset_final.
Proof. unfold scalar_pmp_slot16_not_tor_locked, sail_pmpcfg. vm_compute. reflexivity. Qed.

Local Opaque ActualResetRHart.actual_reset_final.

Lemma scalar_pmp_slot16_not_tor_locked_board_reset ram_size :
  scalar_pmp_slot16_not_tor_locked (scalar_board_reset_sail_state ram_size).
Proof.
  unfold scalar_pmp_slot16_not_tor_locked, sail_pmpcfg, scalar_board_reset_sail_state,
    scalar_actual_reset_board_state.
  do 10 rewrite register_lookup_set_other by reflexivity.
  change (scalar_pmp_slot16_not_tor_locked ActualResetRHart.actual_reset_final).
  exact scalar_pmp_slot16_not_tor_locked_actual_reset.
Qed.

Lemma scalar_pmp_slot16_not_tor_locked_exact_board_reset ram_size :
  scalar_pmp_slot16_not_tor_locked
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size)).
Proof.
  unfold scalar_pmp_slot16_not_tor_locked, sail_pmpcfg.
  rewrite scalar_configure_exact_board_pma_other by discriminate.
  change (scalar_pmp_slot16_not_tor_locked (scalar_board_reset_sail_state ram_size)).
  exact (scalar_pmp_slot16_not_tor_locked_board_reset ram_size).
Qed.

Lemma scalar_pmp_slot16_pmpcfg_state_unchanged (second : bool) s value :
  sail_pmpcfg (scalar_pmpcfg_register_write_state second s value) 16 = sail_pmpcfg s 16.
Proof.
  change (scalar_pmpcfg_register_at (scalar_pmpcfg_register_write_state second s value) 16 =
    scalar_pmpcfg_register_at s 16).
  rewrite scalar_pmpcfg_register_write_state_at by lia.
  destruct second; cbn [scalar_pmpcfg_register_base].
  - destruct (decide (8 <= 16 < 8 + 8)); [lia|reflexivity].
  - destruct (decide (0 <= 16 < 0 + 8)); [lia|reflexivity].
Qed.

Theorem sail_pmpWriteCfgReg_preserves_pmp_slot16 fallback (second : bool) s final value trace :
  sail_run (with_registers fallback) (Sail.pmpWriteCfgReg (if second then 2 else 0) value)
    s tt final trace ->
  sail_pmpcfg final 16 = sail_pmpcfg s 16.
Proof.
  intro Hrun.
  destruct (sail_pmpcfg_register_write_exact fallback second s value) as (texact & Hexact).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexact) as (_ & -> & _).
  apply scalar_pmp_slot16_pmpcfg_state_unchanged.
Qed.

Corollary sail_pmpWriteCfgReg_preserves_pmp_slot16_not_tor_locked fallback (second : bool) s final value trace :
  sail_run (with_registers fallback) (Sail.pmpWriteCfgReg (if second then 2 else 0) value)
    s tt final trace ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros Hrun Hbefore.
  unfold scalar_pmp_slot16_not_tor_locked in *.
  now rewrite (sail_pmpWriteCfgReg_preserves_pmp_slot16 _ _ _ _ _ _ Hrun).
Qed.

Theorem sail_pmpcfg_csr_write_preserves_pmp_slot16 fallback (second : bool) s final value result trace :
  sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpcfg_csr_addr second) value)
    s result final trace ->
  sail_pmpcfg final 16 = sail_pmpcfg s 16.
Proof.
  intro Hrun.
  destruct (sail_pmpcfg_csr_write_exact fallback second s value) as (texact & Hexact).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexact) as (_ & -> & _).
  apply scalar_pmp_slot16_pmpcfg_state_unchanged.
Qed.

