(** * The source reset MISA profile rules out disabled-C branch traps *)
From Stdlib Require Import Relations.Relation_Operators ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  BoardMisaPreservation MachineRegisterEquiv HartStateEquiv JumpAlignment IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Lemma scalar_sail_misa_flags_of_source_profile sys hid h s :
  sys_misa_profile sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  sail_misa_c_enabled s /\
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true.
Proof.
  intros Hprofile Hlookup Hrel.
  pose proof (Hprofile hid h Hlookup) as Hsrc_misa.
  pose proof (rh_machine_csrs h s Hrel) as Hcs.
  split.
  - apply (proj2 (related_misa_c _ _ Hcs)).
    rewrite Hsrc_misa. reflexivity.
  - change (@eq_vec 1 (Sail._get_Misa_S
      (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true).
    rewrite (R_mc_misa _ _ Hcs), Hsrc_misa. reflexivity.
Qed.

Theorem scalar_sail_reachable_hart_misa_flags `{FloatOps} board
    pc dtb ram disk sectors sys hid h s :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  R_hart h s ->
  sail_misa_c_enabled s /\
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true.
Proof.
  intros Hsteps Hlookup Hrel.
  apply (scalar_sail_misa_flags_of_source_profile sys hid h s);
    [exact (reachable_system_misa_profile board pc dtb ram disk sectors sys Hsteps) | exact Hlookup | exact Hrel].
Qed.
