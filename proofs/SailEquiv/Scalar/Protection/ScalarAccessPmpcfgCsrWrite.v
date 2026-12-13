(** * Exact packed PMP configuration CSR reads and writes in RV64 *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  CsrEquiv_PlainRw ScalarAccessPmpcfgRegisterWrite.

Open Scope Z_scope.

Definition scalar_pmpcfg_csr_addr (second : bool) : csr_addr :=
  if second then Z_to_bv 12 0x3a2 else Z_to_bv 12 0x3a0.

Definition scalar_sail_pmpcfg_packed (second : bool) s : word64 :=
  let base := scalar_pmpcfg_register_base second in
  let byte i : mword 8 := scalar_pmpcfg_register_at s (base + i) in
  @concat_vec 8 56 (byte 7)
    (@concat_vec 8 48 (byte 6)
      (@concat_vec 8 40 (byte 5)
        (@concat_vec 8 32 (byte 4)
          (@concat_vec 8 24 (byte 3)
            (@concat_vec 8 16 (byte 2)
              (@concat_vec 8 8 (byte 1) (byte 0))))))).

Local Lemma scalar_pmpcfg_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM (eq_refl true).
Proof. reflexivity. Qed.

Theorem sail_pmpcfg_register_read_exact fallback (second : bool) s :
  exists tr, sail_run (with_registers fallback) (Sail.pmpReadCfgReg (if second then 2 else 0))
    s (scalar_sail_pmpcfg_packed second s) s tr.
Proof.
  destruct second; unfold Sail.pmpReadCfgReg.
  - change (Z.eqb (Z.rem 2 2) 0) with true.
    rewrite scalar_pmpcfg_assert_true, bind_returnM_m.
    eexists. do 8 (econstructor; [reflexivity|cbn beta]). constructor.
  - change (Z.eqb (Z.rem 0 2) 0) with true.
    rewrite scalar_pmpcfg_assert_true, bind_returnM_m.
    eexists. do 8 (econstructor; [reflexivity|cbn beta]). constructor.
Qed.

Theorem sail_pmpcfg_csr_read_exact fallback (second : bool) s :
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_pmpcfg_csr_addr second))
    s (scalar_sail_pmpcfg_packed second s) s tr.
Proof.
  destruct second.
  - exact (sail_pmpcfg_register_read_exact fallback true s).
  - exact (sail_pmpcfg_register_read_exact fallback false s).
Qed.

Theorem sail_pmpcfg_csr_write_exact fallback (second : bool) s (v : word64) :
  let changed := scalar_pmpcfg_register_write_state second s v in
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpcfg_csr_addr second) v)
    s (@Values.Ok word64 unit (scalar_sail_pmpcfg_packed second changed)) changed tr.
Proof.
  intros changed.
  assert (Hprogram : Sail.write_CSR (scalar_pmpcfg_csr_addr second) v =
    ST.Defs.bind (ST.Defs.bind0 (Sail.pmpWriteCfgReg (if second then 2 else 0) v)
      (Sail.pmpReadCfgReg (if second then 2 else 0))) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback))).
  { destruct second; reflexivity. }
  rewrite Hprogram.
  eapply SailIrqUpdate.bind_exists.
  - unfold ST.Defs.bind0. eapply SailIrqUpdate.bind_exists.
    + exact (sail_pmpcfg_register_write_exact fallback second s v).
    + exact (sail_pmpcfg_register_read_exact fallback second changed).
  - cbn beta. apply SailIrqUpdate.return_runs.
Qed.
