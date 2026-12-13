(** * Reachable source CSR prerequisites for MRET and SRET *)
From Stdlib Require Import Relations.Relation_Operators ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMisaPreservation BoardMstatusSdPreservation
  ScalarMstatusModePreservation ScalarAccessReachableEpc PrivEquiv_MretSret.

Open Scope Z_scope.

Theorem reachable_hart_return_csrs `{FloatOps} board
    pc dtb ram disk sectors sys hid h :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  let cs := hart_csr h in
  bv_extract 11 2 (csr_mstatus cs) <> Z_to_bv 2 2 /\
  bv_bit (csr_mstatus cs) 39 = false /\
  bv_bit (csr_misa cs) 20 = true /\
  bv_bit (csr_misa cs) 18 = true /\
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs /\
  epc_aligned (csr_misa cs) (csr_mepc cs) /\
  epc_aligned (csr_misa cs) (csr_sepc cs).
Proof.
  intros Hsteps Hlookup cs.
  destruct (reachable_system_scalar_mstatus_mode_legal board pc dtb ram disk sectors sys Hsteps
    hid h Hlookup) as (Hmpv & Hmpp).
  assert (Hmpp' : bv_extract 11 2 (csr_mstatus cs) <> Z_to_bv 2 2).
  { intro Heq. apply Hmpp. fold cs. now rewrite Heq. }
  pose proof (reachable_system_misa_profile board pc dtb ram disk sectors sys Hsteps
    hid h Hlookup) as Hmisa.
  pose proof (reachable_system_mstatus_sd_synced board pc dtb ram disk sectors sys Hsteps
    hid h Hlookup) as Hsd.
  destruct (reachable_hart_exception_pcs_aligned board pc dtb ram disk sectors sys hid h
    Hsteps Hlookup) as (Hmepc & Hsepc).
  fold cs in Hmisa. split; [exact Hmpp'|]. split; [exact Hmpv|].
  split; [rewrite Hmisa; reflexivity|]. split; [rewrite Hmisa; reflexivity|].
  split; [exact Hsd|now split].
Qed.
