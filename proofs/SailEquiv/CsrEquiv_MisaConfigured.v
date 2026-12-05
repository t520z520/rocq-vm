From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate.
Open Scope Z_scope.

Lemma generated_misa_keeps_configured_value (v : word64) :
  Sail.legalize_misa rva20s64_misa v = ST.returnM rva20s64_misa.
Proof. vm_compute. reflexivity. Qed.

Definition configured_misa_register : ST.register := ST.R_bitvector_64 ST.misa.

Theorem sail_write_misa_keeps_configured_value fallback s (v : word64) :
  ST.register_lookup configured_misa_register s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (Z_to_bv 12 0x301) v) s (@Values.Ok word64 unit rva20s64_misa)
    (ST.register_set configured_misa_register rva20s64_misa s) tr.
Proof.
  intro Hmisa.
  unfold Sail.write_CSR.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg configured_misa_register) (fun old =>
      ST.Defs.bind (Sail.legalize_misa old v) (fun new =>
      ST.Defs.bind0 (ST.Defs.write_reg configured_misa_register new)
        (ST.Defs.bind (ST.Defs.read_reg configured_misa_register)
          (fun stored => ST.returnM (@Values.Ok word64 unit stored))))))
    s (@Values.Ok word64 unit rva20s64_misa)
      (ST.register_set configured_misa_register rva20s64_misa s) tr).
  eapply bind_exists with (v := rva20s64_misa) (s1 := s).
  - rewrite <- Hmisa. exact (read_reg_runs fallback s configured_misa_register).
  - cbn beta. rewrite generated_misa_keeps_configured_value.
    eapply bind_exists with (v := rva20s64_misa) (s1 := s); [apply return_runs |].
    cbn beta. unfold ST.Defs.bind0.
    set (updated := ST.register_set configured_misa_register rva20s64_misa s).
    eapply bind_exists with (v := tt) (s1 := updated); [exact (write_reg_runs fallback s configured_misa_register rva20s64_misa) |].
    cbn beta.
    assert (Hstored : ST.register_lookup configured_misa_register updated = rva20s64_misa)
      by apply register_lookup_set_same.
    eapply bind_exists with (v := rva20s64_misa) (s1 := updated).
    + rewrite <- Hstored. exact (read_reg_runs fallback updated configured_misa_register).
    + apply return_runs.
Qed.
