(** * The exact supervisor status read on reachable machine harts. *)
From Stdlib Require Import Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge HartStateEquiv
  CsrEquiv_Mstatus BoardMstatusSdPreservation BoardSstatusFixedPreservation ScalarAccessSstatusView.

Theorem reachable_board_sstatus_machine_read_agrees `{FloatOps}
    board pc dtb ram disk sectors sys hid h s cfg irqs mtime :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  hart_priv h = PrivM ->
  exists tr,
    sail_run (with_registers reject_effects) (Sail.read_CSR sstatus_addr)
      s (get_sstatus (hart_csr h)) s tr /\
    csr_read cfg (hart_csr h) PrivM irqs mtime sstatus_addr = Some (get_sstatus (hart_csr h)).
Proof.
  intros Hreach Hlookup Hrel Hmachine.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine).
  { now rewrite (R_hart_privilege _ _ Hrel), Hmachine. }
  apply sail_read_sstatus_agrees.
  - exact (R_hart_machine_csrs _ _ Hrel).
  - exact Hpriv.
  - apply sail_sstatus_view_agrees.
    + exact (reachable_board_hart_sstatus_fixed_clear board pc dtb ram disk sectors sys
        Hreach hid h Hlookup).
    + exact (reachable_system_mstatus_sd_synced board pc dtb ram disk sectors sys
        Hreach hid h Hlookup).
Qed.
