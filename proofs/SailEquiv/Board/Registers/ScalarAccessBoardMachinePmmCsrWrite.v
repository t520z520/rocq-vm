(** * Generated machine-security CSR access and PMM preservation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate FenceEquiv
  SailRunDeterminism SailRunBindInversion ScalarAccessPointerMask
  ScalarAccessBoardMachinePmmLegalize.

Open Scope Z_scope.

Local Definition mseccfg_address : mword 12 := Z_to_bv 12 0x747.
Local Definition mseccfg_register : ST.register := ST.R_bitvector_64 ST.mseccfg.

(** The configured instruction access check rejects this CSR because the
    extensions that would expose it are disabled. *)
Lemma sail_board_mseccfg_access_disabled priv access :
  Sail.is_CSR_accessible mseccfg_address priv access = ST.returnM false.
Proof. unfold mseccfg_address. vm_compute. reflexivity. Qed.

(** The lower-level CSR write still preserves PMM whenever it is run. *)
Theorem sail_board_write_mseccfg_preserves_pmm fallback requested s result final trace :
  sail_run (with_registers fallback) (Sail.write_CSR mseccfg_address requested)
    s result final trace ->
  Sail._get_Seccfg_PMM (ST.register_lookup mseccfg_register final) =
  Sail._get_Seccfg_PMM (ST.register_lookup mseccfg_register s).
Proof.
  intro Hrun.
  change (sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg mseccfg_register) (fun old =>
      ST.Defs.bind (Sail.legalize_mseccfg old requested) (fun written =>
      ST.Defs.bind0 (ST.Defs.write_reg mseccfg_register written)
        (ST.Defs.bind (ST.Defs.read_reg mseccfg_register)
          (fun stored => ST.returnM (@Values.Ok word64 unit stored))))))
    s result final trace) in Hrun.
  destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hrun)
    as (old & after_read & tread & tail_read & Hread & Htail & _).
  destruct (read_reg_runs fallback s mseccfg_register) as (tread' & Hread').
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hread')
    as (-> & -> & _).
  destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Htail)
    as (written & after_legalize & tlegalize & tail_legalize & Hlegalize & Hstore & _).
  set (updated := ST.register_set mseccfg_register written after_legalize).
  assert (Hstore' : exists tstore, sail_run (with_registers fallback)
    (ST.Defs.bind0 (ST.Defs.write_reg mseccfg_register written)
      (ST.Defs.bind (ST.Defs.read_reg mseccfg_register)
        (fun stored => ST.returnM (@Values.Ok word64 unit stored))))
    after_legalize (@Values.Ok word64 unit written) updated tstore).
  {
    unfold ST.Defs.bind0.
    eapply bind_exists with (v := tt) (s1 := updated).
    - exact (write_reg_runs fallback after_legalize mseccfg_register written).
    - cbn beta.
      assert (Hread_back : ST.register_lookup mseccfg_register updated = written)
        by apply register_lookup_set_same.
      eapply bind_exists with (v := written) (s1 := updated).
      + rewrite <- Hread_back. exact (read_reg_runs fallback updated mseccfg_register).
      + apply return_runs.
  }
  destruct Hstore' as (tstore & Hstore').
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hstore Hstore')
    as (_ & -> & _).
  unfold updated. rewrite register_lookup_set_same.
  exact (sail_board_legalize_mseccfg_preserves_pmm _ _ _ _ _ _ _ Hlegalize).
Qed.

Corollary sail_board_write_mseccfg_keeps_machine_pmm_disabled
    fallback requested s result final trace :
  scalar_pmm_disabled s PrivM ->
  sail_run (with_registers fallback) (Sail.write_CSR mseccfg_address requested)
    s result final trace ->
  scalar_pmm_disabled final PrivM.
Proof.
  intros Hdisabled Hrun. unfold scalar_pmm_disabled in *.
  exact (eq_trans (sail_board_write_mseccfg_preserves_pmm _ _ _ _ _ _ Hrun) Hdisabled).
Qed.
