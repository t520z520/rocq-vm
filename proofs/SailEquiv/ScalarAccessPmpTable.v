(** * Relating the scalar PMP scan to the architectural PMP register table *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter
  PmpEquiv PmpEquivTorRun Sv39EquivPmpScan HartStateEquiv
  ScalarAccessPmpScan ScalarAccessSailPma.

Open Scope Z_scope.

Theorem scalar_pmp_matches_from_table st s pa bytes :
  R_sv39_pmp_table st s ->
  (forall i, pmpcfg_mode (pmp_cfg st i) = PmpNAPOT -> bv_unsigned (pmp_addr st i) < 2 ^ 54) ->
  0 <= bytes < bv_modulus 64 ->
  R_scalar_pmp_matches st s pa bytes.
Proof.
  intros Htable Hlegal Hbytes.
  constructor.
  - exact (sv39_pmp_table_cfg _ _ Htable).
  - intro i. apply pmp_match_entry_from_table; [exact Htable | |].
    + intros j Hmode. now apply pmp_napot_bounds_legal, Hlegal.
    + rewrite (ScalarAccessSailPma.scalar_pma_to_bits64 bytes Hbytes), uint_bv_unsigned64.
      now apply Z_to_bv_small.
Qed.

Lemma scalar_pmp_table_from_r_pmp cs s :
  R_pmp cs s -> R_sv39_pmp_table (csr_pmp cs) s.
Proof.
  intros [Hcfg Haddr]. constructor; intro i; symmetry; [apply Hcfg | apply Haddr].
Qed.

Theorem sail_scalar_pmp_scan_from_r_pmp base size cs s ram pa bytes priv acc :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 <= bytes < bv_modulus 64 ->
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (s, ram)
    (scalar_pmp_result acc
      (pmp_check_loop (csr_pmp cs) priv (bv_unsigned pa) bytes acc all_pmp_indices))
    (s, ram) tr.
Proof.
  intros Hpmp Hlegal Hbytes.
  apply sail_scalar_pmp_scan_agrees, scalar_pmp_matches_from_table.
  - now apply scalar_pmp_table_from_r_pmp.
  - intros i _. apply Hlegal.
  - exact Hbytes.
Qed.
