(** * The source CSR map rejects machine security configuration accesses *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.

Open Scope Z_scope.

Lemma scalar_source_csr_read_mseccfg_none cfg cs priv irqs mtime :
  csr_read cfg cs priv irqs mtime (Z_to_bv 12 0x747) = None.
Proof. destruct priv; vm_compute; reflexivity. Qed.

Lemma scalar_source_csr_write_mseccfg_none cs priv value :
  csr_write cs priv (Z_to_bv 12 0x747) value = None.
Proof. destruct priv; vm_compute; reflexivity. Qed.
