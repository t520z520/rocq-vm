(** * Generated machine-mode writes to sie. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge SailPostlude SailIrqUpdate
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_SupervisorRw
  ScalarAccessMieGeneralMask ScalarAccessSieRead ScalarAccessSieWriteMask.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_write_sie_machine fallback s value :
  let old := ST.register_lookup trap_mie_reg s in
  let delegation := ST.register_lookup trap_mideleg_reg s in
  let written := bv_masked_write old value (bv_and mie_mask delegation) in
  let final := ST.register_set trap_mie_reg written s in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mie_write_old_supported old ->
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR scalar_sie_addr value) s
    (@Values.Ok word64 unit (Sail.lower_mie written delegation)) final tr.
Proof.
  intros old delegation written final Hpriv Hsupported.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun virtual =>
      if virtual then
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie =>
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hideleg)) (fun hidden =>
        ST.Defs.bind (Sail.legalize_vsie mie hidden value) (fun update =>
        ST.Defs.bind (ST.Defs.write_reg trap_mie_reg update) (fun _ =>
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie' =>
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hideleg)) (fun hidden' =>
        ST.Defs.bind (Sail.lower_mie_to_vsie mie' hidden')
          (fun result => ST.returnM (@Values.Ok word64 unit result))))))))
      else
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie =>
        ST.Defs.bind (ST.Defs.read_reg trap_mideleg_reg) (fun delegated =>
        ST.Defs.bind (Sail.legalize_sie mie delegated value) (fun update =>
        ST.Defs.bind (ST.Defs.write_reg trap_mie_reg update) (fun _ =>
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie' =>
        ST.Defs.bind (ST.Defs.read_reg trap_mideleg_reg) (fun delegated' =>
          ST.returnM (@Values.Ok word64 unit (Sail.lower_mie mie' delegated')))))))))) s
    (@Values.Ok word64 unit (Sail.lower_mie written delegation)) final tr).
  unfold Sail.inVirtualPrivilege.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_read_reg_runs fallback s trap_mie_reg) as (tm & Hm).
  destruct (sail_read_reg_runs fallback s trap_mideleg_reg) as (td & Hd).
  destruct (sail_legalize_sie_agrees fallback s old delegation value Hsupported) as (tl & Hl).
  destruct (write_reg_runs fallback s trap_mie_reg written) as (tw & Hw).
  destruct (sail_read_reg_runs fallback final trap_mie_reg) as (tm' & Hm').
  destruct (sail_read_reg_runs fallback final trap_mideleg_reg) as (td' & Hd').
  unfold final in Hm', Hd'.
  rewrite register_lookup_set_same in Hm'.
  rewrite register_lookup_set_other in Hd' by reflexivity.
  exists ((tp ++ []) ++ tm ++ td ++ tl ++ tw ++ tm' ++ td' ++ [])%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind; [exact Hm | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hd | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hl | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hw | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hm' | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hd' | cbn beta iota zeta].
    constructor.
Qed.
