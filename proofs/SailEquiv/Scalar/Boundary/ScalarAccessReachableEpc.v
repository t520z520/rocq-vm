(** * Exception-return target alignment at reachable Sail board boundaries *)
From Stdlib Require Import Relations.Relation_Operators ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv MachineRegisterEquiv
  BoardMisaPreservation BoardEpcAlignment PrivEquiv_MretSret.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem reachable_hart_exception_pcs_aligned `{FloatOps} board
    pc dtb ram disk sectors sys hid h :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  let cs := hart_csr h in
  epc_aligned (csr_misa cs) (csr_mepc cs) /\ epc_aligned (csr_misa cs) (csr_sepc cs).
Proof.
  intros Hsteps Hlookup cs.
  pose proof (reachable_system_misa_profile board pc dtb ram disk sectors sys Hsteps
    hid h Hlookup) as Hmisa.
  destruct (reachable_system_epc_bit0_clear board pc dtb ram disk sectors sys Hsteps
    hid h Hlookup) as (Hmachine & Hsupervisor).
  unfold epc_aligned. fold cs in Hmisa. rewrite Hmisa.
  assert (HC : bv_bit rva20s64_misa 2 = true) by reflexivity.
  rewrite HC. repeat split; try assumption; discriminate.
Qed.

Theorem related_reachable_sail_exception_pcs_aligned `{FloatOps} board
    pc dtb ram disk sectors sys hid h s :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  let misa := ST.register_lookup SailPostlude.sail_misa_reg s in
  epc_aligned misa (ST.register_lookup (ST.R_bitvector_64 ST.mepc) s) /\
  epc_aligned misa (ST.register_lookup (ST.R_bitvector_64 ST.sepc) s).
Proof.
  intros Hsteps Hlookup Hrel misa.
  unfold misa.
  pose proof (R_hart_machine_csrs _ _ Hrel) as Hmachine.
  pose proof (R_hart_supervisor_csrs _ _ Hrel) as Hsupervisor.
  rewrite (R_mc_misa _ _ Hmachine), (R_mc_mepc _ _ Hmachine), (R_sc_sepc _ _ Hsupervisor).
  now apply (reachable_hart_exception_pcs_aligned board pc dtb ram disk sectors sys hid h).
Qed.
