(** * CSR values for a reset-time TOR executable aperture and User entry *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import PmpAddressPreservation Sv39EquivPmpScan
  CsrEquiv_TrapCsrs ScalarAccessPmpcfgCsrWrite ScalarAccessPmpaddrIndexedCsr.

Open Scope Z_scope.

Definition scalar_reset_pmp_user_entry : word64 := Z_to_bv 64 0x80001000.
Definition scalar_reset_pmp_tor_x : word64 := Z_to_bv 64 0x0c.

Theorem scalar_reset_pmp_tor_setup :
  exists after_addr after_cfg after_epc,
    csr_write init_csr_state PrivM (scalar_pmpaddr_indexed_csr 0) scalar_reset_pmp_user_entry =
      Some after_addr /\
    csr_write after_addr PrivM (scalar_pmpcfg_csr_addr false) scalar_reset_pmp_tor_x =
      Some after_cfg /\
    csr_write after_cfg PrivM trap_mepc_addr scalar_reset_pmp_user_entry =
      Some after_epc /\
    csr_mepc after_epc = scalar_reset_pmp_user_entry /\
    bv_extract 11 2 (csr_mstatus after_epc) = Z_to_bv 2 0 /\
    satp_mode (csr_satp after_epc) = 0 /\
    sv39_pmp_addresses_legal (csr_pmp after_epc) /\
    pmp_check (csr_pmp after_epc) PrivU scalar_reset_pmp_user_entry W4 AccFetch = true.
Proof.
  set (after_addr := match csr_write init_csr_state PrivM (scalar_pmpaddr_indexed_csr 0)
    scalar_reset_pmp_user_entry with Some cs => cs | None => init_csr_state end).
  set (after_cfg := match csr_write after_addr PrivM (scalar_pmpcfg_csr_addr false)
    scalar_reset_pmp_tor_x with Some cs => cs | None => after_addr end).
  set (after_epc := match csr_write after_cfg PrivM trap_mepc_addr scalar_reset_pmp_user_entry with
    Some cs => cs | None => after_cfg end).
  assert (Haddr : csr_write init_csr_state PrivM (scalar_pmpaddr_indexed_csr 0)
    scalar_reset_pmp_user_entry = Some after_addr) by reflexivity.
  assert (Hcfg : csr_write after_addr PrivM (scalar_pmpcfg_csr_addr false)
    scalar_reset_pmp_tor_x = Some after_cfg) by reflexivity.
  assert (Hepc : csr_write after_cfg PrivM trap_mepc_addr scalar_reset_pmp_user_entry =
    Some after_epc) by reflexivity.
  assert (Hlegal : sv39_pmp_addresses_legal (csr_pmp init_csr_state)).
  { apply sv39_pmp_addresses_legal_init. }
  exists after_addr, after_cfg, after_epc.
  refine (conj Haddr (conj Hcfg (conj Hepc _))).
  split; [apply bv_eq; vm_compute; reflexivity|].
  split; [apply bv_eq; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split.
  - exact (csr_write_preserves_pmp_addresses _ _ _ _ _ Hepc
      (csr_write_preserves_pmp_addresses _ _ _ _ _ Hcfg
        (csr_write_preserves_pmp_addresses _ _ _ _ _ Haddr Hlegal))).
  - vm_compute. reflexivity.
Qed.
