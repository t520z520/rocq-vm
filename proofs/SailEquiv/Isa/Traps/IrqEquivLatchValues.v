From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  IrqEquivSelect IrqEquivGetPendingSet.

Open Scope Z_scope.

Local Definition mip_status := ST.R_bitvector_64 ST.mstatus.

Definition generated_mie_at (s : ST.regstate) (p : PrivilegeMode) : bool :=
  match p with
  | PrivM => @eq_vec 1 (Sail._get_Mstatus_MIE (ST.register_lookup mip_status s)) ('b"1")
  | PrivS | PrivU => true
  end.

Definition generated_sie_at (s : ST.regstate) (p : PrivilegeMode) : bool :=
  match p with
  | PrivM => false
  | PrivS => @eq_vec 1 (Sail._get_Mstatus_SIE (ST.register_lookup mip_status s)) ('b"1")
  | PrivU => true
  end.

Definition irq_mode_in_sail (p : PrivilegeMode) : ST.Privilege :=
  match p with PrivM => ST.Machine | PrivS => ST.Supervisor | PrivU => ST.User end.

Lemma machine_irq_mie_exact fallback s :
  exists tr, sail_run (with_registers fallback) (irq_mie_latch ST.Machine)
    s (generated_mie_at s PrivM) s tr.
Proof.
  unfold irq_mie_latch, ST.Defs.or_boolM.
  eapply bind_exists with (v := generated_mie_at s PrivM) (s1 := s).
  - unfold ST.Defs.and_boolM.
    replace (Instances.generic_eq ST.Machine ST.Machine) with true
      by (vm_compute; reflexivity).
    eapply bind_exists with (v := ST.register_lookup mip_status s) (s1 := s).
    + apply read_reg_runs.
    + apply return_runs.
  - cbn beta. destruct (generated_mie_at s PrivM); apply return_runs.
Qed.

Lemma supervisor_irq_sie_exact fallback s :
  exists tr, sail_run (with_registers fallback) (irq_sie_latch ST.Supervisor)
    s (generated_sie_at s PrivS) s tr.
Proof.
  unfold irq_sie_latch, ST.Defs.or_boolM.
  eapply bind_exists with (v := generated_sie_at s PrivS) (s1 := s).
  - unfold ST.Defs.and_boolM.
    replace (Instances.generic_eq ST.Supervisor ST.Supervisor) with true
      by (vm_compute; reflexivity).
    eapply bind_exists with (v := ST.register_lookup mip_status s) (s1 := s).
    + apply read_reg_runs.
    + apply return_runs.
  - cbn beta. destruct (generated_sie_at s PrivS); apply return_runs.
Qed.

Lemma sail_msu_latches_exact fallback s mode :
  let p := irq_mode_in_sail mode in
  (exists tr, sail_run (with_registers fallback) (irq_mie_latch p)
    s (generated_mie_at s mode) s tr) /\
  (exists tr, sail_run (with_registers fallback) (irq_sie_latch p)
    s (generated_sie_at s mode) s tr) /\
  (exists tr, sail_run (with_registers fallback) (irq_vsie_latch p) s false s tr).
Proof.
  cbn zeta. destruct mode; cbn [irq_mode_in_sail generated_mie_at generated_sie_at].
  - destruct (user_irq_latches_runs fallback s) as (tm & ts & tv & Hm & Hs & Hv).
    repeat split; eauto.
  - split.
    + unfold irq_mie_latch, ST.Defs.or_boolM.
      eapply bind_exists with (v := false) (s1 := s).
      * unfold ST.Defs.and_boolM.
        replace (Instances.generic_eq ST.Supervisor ST.Machine) with false
          by (vm_compute; reflexivity). apply return_runs.
      * cbn beta iota. apply return_runs.
    + split.
      * apply supervisor_irq_sie_exact.
      * unfold irq_vsie_latch, ST.Defs.or_boolM.
        eapply bind_exists with (v := false) (s1 := s).
        -- unfold ST.Defs.and_boolM.
           replace (Instances.generic_eq ST.Supervisor ST.VirtualSupervisor) with false
             by (vm_compute; reflexivity). apply return_runs.
        -- cbn beta iota. apply return_runs.
  - split; [apply machine_irq_mie_exact |]. split.
    + unfold irq_sie_latch, ST.Defs.or_boolM.
      eapply bind_exists with (v := false) (s1 := s).
      * unfold ST.Defs.and_boolM.
        replace (Instances.generic_eq ST.Machine ST.Supervisor) with false
          by (vm_compute; reflexivity). apply return_runs.
      * cbn beta iota. apply return_runs.
    + unfold irq_vsie_latch, ST.Defs.or_boolM.
      eapply bind_exists with (v := false) (s1 := s).
      * unfold ST.Defs.and_boolM.
        replace (Instances.generic_eq ST.Machine ST.VirtualSupervisor) with false
          by (vm_compute; reflexivity). apply return_runs.
      * cbn beta iota. apply return_runs.
Qed.

Theorem sail_msu_pending_with_actual_latches fallback s mode M D ip pm ps :
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_H) s false s tr) ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr) ->
  ST.register_lookup r_mie s = M ->
  @eq_vec 64 M sail_zero64 = false ->
  ST.register_lookup sail_r_mideleg s = D ->
  irq_pending_m ip M D = pm -> irq_pending_s ip M D = ps ->
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet (irq_mode_in_sail mode))
    s (irq_get_pending_result (generated_mie_at s mode) (generated_sie_at s mode) pm ps) s tr.
Proof.
  intros HS HH Hip Hmie Hnonzero Hmideleg Hpm Hps.
  destruct (sail_msu_latches_exact fallback s mode) as [Hm [Hs Hv]].
  eapply getPendingSet_msu_runs; eassumption.
Qed.
