(** * Configured direct writes of mcounteren and scounteren *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate SailPostlude
  SailWordOps CsrEquiv_SupervisorVecSatp ScalarAccessMachineCounterenRead.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_counteren_write_value (value : word64) : word32 :=
  bv_and (bv_extract 0 32 value) (Z_to_bv 32 7).

Definition scalar_counteren_selected (supervisor : bool) (cs : CsrState) : word32 :=
  if supervisor then csr_scounteren cs else csr_mcounteren cs.

Theorem sail_counteren_legalization_agrees (supervisor : bool) (old : word32) (value : word64) :
  (if supervisor then Sail.legalize_scounteren old value else Sail.legalize_mcounteren old value) =
    scalar_counteren_write_value value.
Proof.
  destruct supervisor; unfold Sail.legalize_scounteren, Sail.legalize_mcounteren, Sail.Mk_Counteren;
    rewrite SailWordOps.sail_low32; reflexivity.
Qed.

Theorem scalar_source_counteren_write_agrees supervisor cs cs' value :
  csr_write cs PrivM (machine_counteren_read_addr supervisor) value = Some cs' ->
  scalar_counteren_selected supervisor cs' = scalar_counteren_write_value value.
Proof. destruct supervisor; intros Hwrite; inversion Hwrite; reflexivity. Qed.

Theorem scalar_counteren_write_csr_available supervisor cs value :
  exists cs', csr_write cs PrivM (machine_counteren_read_addr supervisor) value = Some cs'.
Proof. destruct supervisor; eexists; reflexivity. Qed.

Local Lemma sail_write_mcounteren_exact fallback s (v : word64) :
  let reg := machine_counteren_read_reg false in
  let value := Sail.legalize_mcounteren (ST.register_lookup reg s) v in
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (machine_counteren_read_addr false) v) s
    (@Values.Ok word64 unit (zext64 value))
    (ST.register_set reg value s) tr.
Proof.
  intros reg value.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg reg) (fun w =>
      ST.Defs.bind (ST.Defs.write_reg reg (Sail.legalize_mcounteren w v)) (fun _ =>
      ST.Defs.bind (ST.Defs.read_reg reg) (fun r =>
      ST.returnM (@Values.Ok word64 unit (Sail.zero_extend' 64 r)))))) s
    (@Values.Ok word64 unit (zext64 value))
    (ST.register_set reg value s) tr).
  destruct (sail_read_reg_runs fallback s reg) as [told Hold].
  destruct (SailIrqUpdate.write_reg_runs fallback s reg value) as [twrite Hwrite].
  destruct (sail_read_reg_runs fallback (ST.register_set reg value s) reg) as [tnew Hnew].
  exists (told ++ twrite ++ tnew ++ [])%list.
  eapply sail_run_bind; [exact Hold|].
  cbn beta. eapply sail_run_bind; [exact Hwrite|].
  cbn beta. rewrite register_lookup_set_same in Hnew.
  eapply sail_run_bind; [exact Hnew|].
  cbn beta. rewrite zext64_word32_eq. constructor.
Qed.

Theorem sail_write_counteren_exact fallback s (supervisor : bool) (v : word64) :
  let reg := machine_counteren_read_reg supervisor in
  let value := scalar_counteren_write_value v in
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (machine_counteren_read_addr supervisor) v) s
    (@Values.Ok word64 unit (zext64 value))
    (ST.register_set reg value s) tr.
Proof.
  intros reg value.
  unfold value.
  pose proof (sail_counteren_legalization_agrees supervisor (ST.register_lookup reg s) v) as Hvalue.
  destruct supervisor.
  - rewrite <- Hvalue. exact (sail_write_scounteren_exact fallback s v).
  - rewrite <- Hvalue. exact (sail_write_mcounteren_exact fallback s v).
Qed.

Theorem source_and_sail_counteren_write_agree fallback cs s supervisor value :
  exists cs' tr,
    csr_write cs PrivM (machine_counteren_read_addr supervisor) value = Some cs' /\
    sail_run (with_registers fallback)
      (Sail.write_CSR (machine_counteren_read_addr supervisor) value) s
      (@Values.Ok word64 unit (machine_counteren_value supervisor cs'))
      (ST.register_set (machine_counteren_read_reg supervisor) (scalar_counteren_selected supervisor cs') s) tr.
Proof.
  destruct (scalar_counteren_write_csr_available supervisor cs value) as (cs' & Hsource).
  destruct (sail_write_counteren_exact fallback s supervisor value) as (tr & Hsail).
  exists cs', tr. split; [exact Hsource|].
  change (machine_counteren_value supervisor cs') with
    (zext64 (scalar_counteren_selected supervisor cs')).
  now rewrite (scalar_source_counteren_write_agrees _ _ _ _ Hsource).
Qed.
