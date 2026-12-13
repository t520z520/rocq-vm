(** * Closed Machine fetch permissions through the reset TOR setup *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetPmpTorSetup
  CsrEquiv_TrapCsrs ScalarAccessPmpcfgCsrWrite ScalarAccessPmpaddrIndexedCsr.

Open Scope Z_scope.

Lemma scalar_reset_pmp_tor_machine_fetch cs1 cs2 cs3 :
  csr_write init_csr_state PrivM (scalar_pmpaddr_indexed_csr 0) scalar_reset_pmp_user_entry = Some cs1 ->
  csr_write cs1 PrivM (scalar_pmpcfg_csr_addr false) scalar_reset_pmp_tor_x = Some cs2 ->
  csr_write cs2 PrivM trap_mepc_addr scalar_reset_pmp_user_entry = Some cs3 ->
  pmp_check (csr_pmp cs1) PrivM (Z_to_bv 64 0x80000008) W4 AccFetch = true /\
  pmp_check (csr_pmp cs2) PrivM (Z_to_bv 64 0x8000000c) W4 AccFetch = true /\
  pmp_check (csr_pmp cs3) PrivM (Z_to_bv 64 0x80000010) W4 AccFetch = true /\
  csr_satp cs3 = csr_satp init_csr_state.
Proof.
  intros Haddr Hcfg Hepc.
  set (addr := match csr_write init_csr_state PrivM (scalar_pmpaddr_indexed_csr 0)
    scalar_reset_pmp_user_entry with Some cs => cs | None => init_csr_state end).
  assert (Haddr' : Some addr = Some cs1) by exact Haddr.
  injection Haddr' as <-.
  set (cfg := match csr_write addr PrivM (scalar_pmpcfg_csr_addr false) scalar_reset_pmp_tor_x
    with Some cs => cs | None => addr end).
  assert (Hcfg' : Some cfg = Some cs2) by exact Hcfg.
  injection Hcfg' as <-.
  set (epc := match csr_write cfg PrivM trap_mepc_addr scalar_reset_pmp_user_entry
    with Some cs => cs | None => cfg end).
  assert (Hepc' : Some epc = Some cs3) by exact Hepc.
  injection Hepc' as <-.
  repeat split; vm_compute; reflexivity.
Qed.
