
(** * Exact CSR dispatch and writeback for all implemented PMP address slots *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquivTor
  SailIrqUpdate ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteProjection
  ScalarAccessPmpaddrWriteRelation.

Open Scope Z_scope.

Definition scalar_pmpaddr_indexed_csr (index : nat) : csr_addr :=
  Z_to_bv 12 (0x3b0 + Z.of_nat index).


Lemma sail_pmpaddr_indexed_csr_read_program index :
  (index < 16)%nat ->
  Sail.read_CSR (scalar_pmpaddr_indexed_csr index) = Sail.pmpReadAddrReg (Z.of_nat index).
Proof.
  intro Hindex.
  do 16 (destruct index as [| index]; [reflexivity|]).
  lia.
Qed.

Lemma sail_pmpaddr_indexed_csr_write_program index (value : word64) :
  (index < 16)%nat ->
  Sail.write_CSR (scalar_pmpaddr_indexed_csr index) value =
    ST.Defs.bind (Sail.pmpWriteAddrReg (Z.of_nat index) value) (fun _ =>
      ST.Defs.bind (Sail.pmpReadAddrReg (Z.of_nat index)) (fun readback =>
        ST.returnM (@Values.Ok word64 unit readback))).
Proof.
  intro Hindex.
  do 16 (destruct index as [| index]; [reflexivity|]).
  lia.
Qed.

Lemma sail_pmpaddr_indexed_csr_machine_check index access :
  (index < 16)%nat ->
  Sail.check_CSR_result (scalar_pmpaddr_indexed_csr index) ST.Machine access =
    ST.returnM (ST.CSR_Check_OK tt).
Proof.
  intro Hindex.
  do 16 (destruct index as [| index]; [destruct access; vm_compute; reflexivity|]).
  lia.
Qed.

Theorem sail_pmpaddr_indexed_csr_read_exact fallback s index :
  (index < 16)%nat ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_pmpaddr_indexed_csr index))
    s (sail_pmpaddr s (Z.of_nat index)) s tr.
Proof.
  intro Hindex. rewrite sail_pmpaddr_indexed_csr_read_program by exact Hindex.
  apply sail_pmpaddr_read_exact.
Qed.

Theorem sail_pmpaddr_indexed_csr_write_exact fallback s index (value : word64) :
  let n := Z.of_nat index in
  let changed := scalar_sail_pmpaddr_write_state s n value in
  (index < 16)%nat ->
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpaddr_indexed_csr index) value)
    s (@Values.Ok word64 unit (scalar_sail_pmpaddr_write_value s n value)) changed tr.
Proof.
  intros n changed Hindex.
  rewrite sail_pmpaddr_indexed_csr_write_program by exact Hindex.
  assert (Hlookup : sail_pmpaddr changed n = scalar_sail_pmpaddr_write_value s n value).
  { unfold changed. rewrite scalar_sail_pmpaddr_write_at by (unfold n; lia).
    destruct (Z.eq_dec n n); [reflexivity|contradiction]. }
  eapply SailIrqUpdate.bind_exists with (v := tt) (s1 := changed).
  - apply sail_pmpaddr_write_exact. unfold n. lia.
  - cbn beta.
    eapply SailIrqUpdate.bind_exists with (v := sail_pmpaddr changed n) (s1 := changed).
    + apply sail_pmpaddr_read_exact.
    + cbn beta.
      change (exists tr, sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok word64 unit (sail_pmpaddr changed n)))
        changed (@Values.Ok word64 unit (scalar_sail_pmpaddr_write_value s n value)) changed tr).
      rewrite Hlookup. apply SailIrqUpdate.return_runs.
Qed.

Lemma scalar_pmpaddr_indexed_source_read cfg cs irqs mtime index (Hindex : (index < 16)%nat) :
  csr_read cfg cs PrivM irqs mtime (scalar_pmpaddr_indexed_csr index) =
    Some (pmp_addr (csr_pmp cs) (Fin.of_nat_lt Hindex)).
Proof.
  do 16 (destruct index as [| index]; [reflexivity|]).
  lia.
Qed.

Lemma scalar_pmpaddr_indexed_source_write cs cs' index (value : word64) :
  (index < 16)%nat ->
  csr_write cs PrivM (scalar_pmpaddr_indexed_csr index) value = Some cs' ->
  csr_pmp cs' = write_pmpaddr_idx (csr_pmp cs) index value.
Proof.
  intros Hindex Hwrite.
  do 16 (destruct index as [| index]; [inversion Hwrite; reflexivity|]).
  lia.
Qed.

Lemma scalar_pmpaddr_indexed_source_write_available cs index (value : word64) :
  (index < 16)%nat ->
  exists cs', csr_write cs PrivM (scalar_pmpaddr_indexed_csr index) value = Some cs'.
Proof.
  intro Hindex.
  do 16 (destruct index as [| index]; [eexists; reflexivity|]).
  lia.
Qed.

Corollary sail_pmpaddr_indexed_csr_read_related fallback cs s index (Hindex : (index < 16)%nat) :
  R_pmp cs s ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_pmpaddr_indexed_csr index))
    s (pmp_addr (csr_pmp cs) (Fin.of_nat_lt Hindex)) s tr.
Proof.
  intro Hrel.
  rewrite (scalar_pmpaddr_at_of_nat cs s index Hindex Hrel).
  now apply sail_pmpaddr_indexed_csr_read_exact.
Qed.

Theorem sail_pmpaddr_indexed_csr_write_related fallback cs cs' s index (Hindex : (index < 16)%nat) value :
  R_pmp cs s ->
  csr_write cs PrivM (scalar_pmpaddr_indexed_csr index) value = Some cs' ->
  (index = 15%nat -> Sail.pmpTORLocked (sail_pmpcfg s 16) = false) ->
  exists final tr, sail_run (with_registers fallback) (Sail.write_CSR (scalar_pmpaddr_indexed_csr index) value)
    s (@Values.Ok word64 unit (pmp_addr (csr_pmp cs') (Fin.of_nat_lt Hindex))) final tr /\
    R_pmp cs' final.
Proof.
  intros Hrel Hwrite Htail.
  pose proof (scalar_pmpaddr_indexed_source_write cs cs' index value Hindex Hwrite) as Hsource.
  pose proof (scalar_pmpaddr_write_selected_all cs s index Hindex value Hrel Htail) as Hselected.
  rewrite <- Hsource in Hselected.
  destruct (sail_pmpaddr_indexed_csr_write_exact fallback s index value Hindex) as (tr & Hr).
  exists (scalar_sail_pmpaddr_write_state s (Z.of_nat index) value), tr.
  split.
  - now rewrite Hselected.
  - exact (scalar_pmpaddr_write_preserves_pmp_relation cs cs' s index value Hindex Hrel Hsource Htail).
Qed.

