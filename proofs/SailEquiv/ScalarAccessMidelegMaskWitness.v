(** * A delegation write whose overflow-interrupt bit differs from Sail *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_mideleg_write_overflow_without_sscofpmf fallback s :
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S)
    s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mideleg_addr (Z_to_bv 64 0x2000)) s
    (@Values.Ok word64 unit (Z_to_bv 64 0))
    (ST.register_set trap_mideleg_reg (Z_to_bv 64 0) s) tr.
Proof.
  intros [ts HS].
  apply sail_write_mideleg_exact.
  assert (Hoverflow : Sail.currentlyEnabled ST.Ext_Sscofpmf = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (Hhypervisor : Sail.currentlyEnabled ST.Ext_H = ST.returnM false)
    by (vm_compute; reflexivity).
  unfold Sail.legalize_mideleg.
  rewrite Hoverflow, !Hhypervisor.
  rewrite bind_returnM_m. cbn beta iota zeta.
  exists (ts ++ ts ++ ts ++ []).
  do 3 (eapply sail_run_bind; [exact HS |]; cbn beta iota zeta).
  repeat rewrite bind_returnM_m. cbn beta iota zeta.
  constructor.
Qed.

Theorem source_mideleg_write_preserves_overflow_bit cs :
  exists cs',
    csr_write cs PrivM trap_mideleg_addr (Z_to_bv 64 0x2000) = Some cs' /\
    csr_mideleg cs' = Z_to_bv 64 0x2000.
Proof. eexists. split; [reflexivity |]. apply bv_eq. vm_compute. reflexivity. Qed.

Theorem mideleg_overflow_write_breaks_machine_csr_relation fallback cs s :
  (exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S)
    s true s tr) ->
  exists cs' s' tr,
    csr_write cs PrivM trap_mideleg_addr (Z_to_bv 64 0x2000) = Some cs' /\
    sail_run (with_registers fallback)
      (Sail.write_CSR trap_mideleg_addr (Z_to_bv 64 0x2000)) s
      (@Values.Ok word64 unit (Z_to_bv 64 0)) s' tr /\
    ~ R_machine_csrs cs' s'.
Proof.
  intro HS.
  destruct (source_mideleg_write_preserves_overflow_bit cs) as (cs' & Hsource & Hbit).
  destruct (sail_mideleg_write_overflow_without_sscofpmf fallback s HS) as (tr & Hsail).
  eexists cs', _, tr. split; [exact Hsource|]. split; [exact Hsail|].
  intro Hrelated.
  pose proof (R_mc_mideleg _ _ Hrelated) as Hvalue.
  change (ST.register_lookup trap_mideleg_reg
    (ST.register_set trap_mideleg_reg (Z_to_bv 64 0) s) = csr_mideleg cs') in Hvalue.
  rewrite register_lookup_set_same, Hbit in Hvalue.
  pose proof (f_equal (@bv_unsigned 64) Hvalue) as Hunsigned.
  vm_compute in Hunsigned. discriminate.
Qed.
