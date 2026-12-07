(** * Machine RAM fragments are permitted by an all-off PMP table *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import PmpEquiv.

Open Scope Z_scope.

Lemma scalar_machine_ram_physical_checks_all_off cs access pa len :
  (forall i, pmpcfg_mode (pmp_cfg (csr_pmp cs) i) = PmpOFF) ->
  scalar_first_denied
    (scalar_physical_checks cs PrivM access pa len pma_ram_attrs) = None.
Proof.
  intro Hoff.
  unfold scalar_physical_checks.
  set (native := scalar_uniform_width pa len).
  set (indices := seq 0 (len / width_bytes native)).
  assert (Hcheck : forall address, pmp_check (csr_pmp cs) PrivM address native access = true).
  { intro address. now apply pmp_check_all_off. }
  assert (Hcheck_full : pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa)
    (Z.of_nat len) access all_pmp_indices = true).
  { apply pmp_check_loop_all_off. intros i _. exact (Hoff i). }
  assert (Hpermitted : forall i,
    (let address := bv_add_Z pa (Z.of_nat (i * width_bytes native)) in
     if scalar_aligned_odd_range pa len then
       (match pma_mem_type pma_ram_attrs with
        | MainMemory => true
        | IOMemory => negb (pma_writable pma_ram_attrs)
        end) &&
       pmp_check_loop (csr_pmp cs) PrivM (bv_unsigned pa) (Z.of_nat len) access all_pmp_indices
     else pmp_check (csr_pmp cs) PrivM address native access)%bool = true).
  { intro i. destruct (scalar_aligned_odd_range pa len); [now rewrite Hcheck_full|apply Hcheck]. }
  induction indices as [|i rest IH]; [reflexivity|].
  cbn [map].
  pose proof (Hpermitted i) as Hi. cbn beta zeta in Hi.
  rewrite Hi. exact IH.
Qed.
