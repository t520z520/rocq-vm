From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailIrqUpdate IrqEquivSelect IrqEquivTimerProfile.

Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Definition irq_mie_latch (priv : ST.Privilege) : ST.M bool :=
  ST.Defs.or_boolM
    (ST.Defs.and_boolM
      (ST.returnM (Instances.generic_eq priv ST.Machine))
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.mstatus))
        (fun w => ST.returnM
          (@eq_vec 1 (Sail._get_Mstatus_MIE w) ('b"1")))))
    (ST.returnM (Instances.generic_neq priv ST.Machine)).

Definition irq_sie_latch (priv : ST.Privilege) : ST.M bool :=
  ST.Defs.or_boolM
    (ST.Defs.and_boolM
      (ST.returnM (Instances.generic_eq priv ST.Supervisor))
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.mstatus))
        (fun w => ST.returnM
          (@eq_vec 1 (Sail._get_Mstatus_SIE w) ('b"1")))))
    (ST.returnM (orb (Instances.generic_eq priv ST.User)
      (orb (Instances.generic_eq priv ST.VirtualSupervisor)
           (Instances.generic_eq priv ST.VirtualUser)))).

Definition irq_vsie_latch (priv : ST.Privilege) : ST.M bool :=
  ST.Defs.or_boolM
    (ST.Defs.and_boolM
      (ST.returnM (Instances.generic_eq priv ST.VirtualSupervisor))
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
        (fun w => ST.returnM
          (@eq_vec 1 (Sail._get_Mstatus_SIE w) ('b"1")))))
    (ST.returnM (Instances.generic_eq priv ST.VirtualUser)).

Lemma supervisor_irq_latches_runs fallback s MS
    (Hms : ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = MS)
    (HSIE : @eq_vec 1 (Sail._get_Mstatus_SIE MS) ('b"1") = true) :
  exists trM trS trV,
    sail_run (with_registers fallback) (irq_mie_latch ST.Supervisor)
      s true s trM /\
    sail_run (with_registers fallback) (irq_sie_latch ST.Supervisor)
      s true s trS /\
    sail_run (with_registers fallback) (irq_vsie_latch ST.Supervisor)
      s false s trV.
Proof.
  assert (HM : exists tr, sail_run (with_registers fallback)
      (irq_mie_latch ST.Supervisor) s true s tr).
  { unfold irq_mie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := false) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.Supervisor ST.Machine) with false
        by (vm_compute; reflexivity).
      apply return_runs.
    - cbn beta iota.
      replace (Instances.generic_neq ST.Supervisor ST.Machine) with true
        by (vm_compute; reflexivity).
      apply return_runs. }
  assert (HS : exists tr, sail_run (with_registers fallback)
      (irq_sie_latch ST.Supervisor) s true s tr).
  { unfold irq_sie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := true) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.Supervisor ST.Supervisor) with true
        by (vm_compute; reflexivity).
      eapply bind_exists with (v := ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)
        (s1 := s).
      + apply read_reg_runs.
      + cbn beta. rewrite Hms, HSIE. apply return_runs.
    - cbn beta iota.
      apply return_runs. }
  assert (HV : exists tr, sail_run (with_registers fallback)
      (irq_vsie_latch ST.Supervisor) s false s tr).
  { unfold irq_vsie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := false) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.Supervisor ST.VirtualSupervisor) with false
        by (vm_compute; reflexivity).
      apply return_runs.
    - cbn beta iota.
      replace (Instances.generic_eq ST.Supervisor ST.VirtualUser) with false
        by (vm_compute; reflexivity).
      apply return_runs. }
  destruct HM as [trM HM]. destruct HS as [trS HS]. destruct HV as [trV HV].
  exists trM, trS, trV. repeat split; assumption.
Qed.

Lemma user_irq_latches_runs fallback s :
  exists trM trS trV,
    sail_run (with_registers fallback) (irq_mie_latch ST.User)
      s true s trM /\
    sail_run (with_registers fallback) (irq_sie_latch ST.User)
      s true s trS /\
    sail_run (with_registers fallback) (irq_vsie_latch ST.User)
      s false s trV.
Proof.
  assert (HM : exists tr, sail_run (with_registers fallback)
      (irq_mie_latch ST.User) s true s tr).
  { unfold irq_mie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := false) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.User ST.Machine) with false
        by (vm_compute; reflexivity).
      apply return_runs.
    - cbn beta iota.
      replace (Instances.generic_neq ST.User ST.Machine) with true
        by (vm_compute; reflexivity).
      apply return_runs. }
  assert (HS : exists tr, sail_run (with_registers fallback)
      (irq_sie_latch ST.User) s true s tr).
  { unfold irq_sie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := false) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.User ST.Supervisor) with false
        by (vm_compute; reflexivity).
      apply return_runs.
    - cbn beta iota.
      replace (orb (Instances.generic_eq ST.User ST.User)
          (orb (Instances.generic_eq ST.User ST.VirtualSupervisor)
               (Instances.generic_eq ST.User ST.VirtualUser))) with true
        by (vm_compute; reflexivity).
      apply return_runs. }
  assert (HV : exists tr, sail_run (with_registers fallback)
      (irq_vsie_latch ST.User) s false s tr).
  { unfold irq_vsie_latch, ST.Defs.or_boolM.
    eapply bind_exists with (v := false) (s1 := s).
    - unfold ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.User ST.VirtualSupervisor) with false
        by (vm_compute; reflexivity).
      apply return_runs.
    - cbn beta iota.
      replace (Instances.generic_eq ST.User ST.VirtualUser) with false
        by (vm_compute; reflexivity).
      apply return_runs. }
  destruct HM as [trM HM]. destruct HS as [trS HS]. destruct HV as [trV HV].
  exists trM, trS, trV. repeat split; assumption.
Qed.

Definition irq_pending_m (ip M D : mword 64) : mword 64 :=
  and_vec (and_vec ip M) (not_vec D).
Definition irq_pending_s (ip M D : mword 64) : mword 64 :=
  and_vec (and_vec ip M) D.

Definition irq_get_pending_result (mIE sIE : bool) (pm ps : mword 64) :=
  if andb mIE (neq_vec pm SailIrqUpdate.sail_zero64)
  then Some (pm, ST.Machine)
  else if andb sIE (neq_vec ps SailIrqUpdate.sail_zero64)
       then Some (ps, ST.Supervisor) else None.

Local Lemma mask_no_hideleg (x : mword 64) :
  and_vec x (not_vec sail_zero64) = x.
Proof.
  assert (Hones : not_vec sail_zero64 = Z_to_bv 64 (Z.ones 64)).
  { apply bv_eq. vm_compute. reflexivity. }
  rewrite Hones. apply bv_eq.
  change (bv_unsigned (bv_and x (Z_to_bv 64 (Z.ones 64))) = bv_unsigned x).
  rewrite bv_and_unsigned.
  change (Z.land (bv_unsigned x) (Z.ones 64) = bv_unsigned x).
  rewrite Z.land_ones by lia.
  apply Z.mod_small. exact (bv_unsigned_in_range 64 x).
Qed.

(** Actual generated run, shared by M/S/U. The extension premises are the
    concrete MISA.S and disabled-H runs; HrunMip is the concrete post-update
    read_mip witness. Latch runs are supplied separately. *)
Lemma getPendingSet_msu_runs fallback s priv M D ip pm ps mIE sIE
    (HrunS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_H) s false s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hmie : ST.register_lookup SailIrqUpdate.r_mie s = M)
    (Hmieneq : @eq_vec 64 M SailIrqUpdate.sail_zero64 = false)
    (Hmideleg : ST.register_lookup IrqEquivSelect.sail_r_mideleg s = D)
    (Hpm : irq_pending_m ip M D = pm)
    (Hps : irq_pending_s ip M D = ps)
    (HmLatch : exists tr, sail_run (with_registers fallback)
      (irq_mie_latch priv) s mIE s tr)
    (HsLatch : exists tr, sail_run (with_registers fallback)
      (irq_sie_latch priv) s sIE s tr)
    (HvLatch : exists tr, sail_run (with_registers fallback)
      (irq_vsie_latch priv) s false s tr) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet priv) s
    (irq_get_pending_result mIE sIE pm ps) s tr.
Proof.
  destruct HrunS as [trS HS]. destruct HrunH as [trH HH].
  destruct HrunMip as [trMip HMip].
  destruct HmLatch as [trM HM]. destruct HsLatch as [trSI HSI].
  destruct HvLatch as [trV HV].
  unfold Sail.getPendingSet.
  eapply bind_exists with (v := M) (s1 := s).
  { rewrite <- Hmie. apply read_reg_runs. }
  cbn beta. rewrite zeros64_eq, Hmieneq. cbn beta iota.
  eapply bind_exists with (v := true) (s1 := s); [now exists trS|].
  cbn beta.
  eapply bind_exists with (v := D) (s1 := s).
  { rewrite <- Hmideleg. apply read_reg_runs. }
  cbn beta.
  eapply bind_exists with (v := false) (s1 := s); [now exists trH|].
  cbn beta.
  eapply bind_exists with (v := SailIrqUpdate.sail_zero64) (s1 := s).
  { cbn beta. apply return_runs. }
  cbn beta.
  eapply bind_exists with (v := ip) (s1 := s); [now exists trMip|].
  cbn beta.
  eapply bind_exists with (v := M) (s1 := s); [rewrite <- Hmie; apply read_reg_runs|].
  cbn beta iota.
  eapply bind_exists with (v := mIE) (s1 := s); [now exists trM|].
  cbn beta iota.
  eapply bind_exists with (v := sIE) (s1 := s); [now exists trSI|].
  cbn beta iota.
  eapply bind_exists with (v := false) (s1 := s); [now exists trV|].
  cbn beta iota zeta. rewrite ?zeros64_eq, mask_no_hideleg.
  fold (irq_pending_m ip M D) (irq_pending_s ip M D).
  rewrite Hpm, Hps. apply return_runs.
Qed.

Lemma getPendingSet_supervisor_runs fallback s M D ip pm ps MS
    (HS : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
      ('b"1") = true)
    (Hmie : ST.register_lookup SailIrqUpdate.r_mie s = M)
    (Hmieneq : @eq_vec 64 M SailIrqUpdate.sail_zero64 = false)
    (Hmideleg : ST.register_lookup IrqEquivSelect.sail_r_mideleg s = D)
    (Hms : ST.register_lookup IrqEquivSelect.sail_r_mstatus s = MS)
    (HSIE : @eq_vec 1 (Sail._get_Mstatus_SIE MS) ('b"1") = true)
    (HrunMip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hpm : irq_pending_m ip M D = pm)
    (Hps : irq_pending_s ip M D = ps) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet ST.Supervisor) s
    (irq_get_pending_result true true pm ps) s tr.
Proof.
  destruct (Ext_S_true_runs fallback s
    (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) eq_refl HS)
    as [trS HrunS].
  destruct (Ext_H_false_runs fallback s) as [trH HrunH].
  destruct (supervisor_irq_latches_runs fallback s MS Hms HSIE)
    as [trM [trSI [trV [HM [HSI HV]]]]].
  eapply getPendingSet_msu_runs with (M := M) (D := D) (ip := ip) (pm := pm) (ps := ps)
      (mIE := true) (sIE := true);
    eauto.
Qed.

Lemma getPendingSet_machine_groups_runs fallback s M D ip pm ps MS
    (HS : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
      ('b"1") = true)
    (Hmie : ST.register_lookup SailIrqUpdate.r_mie s = M)
    (Hmieneq : @eq_vec 64 M SailIrqUpdate.sail_zero64 = false)
    (Hmideleg : ST.register_lookup IrqEquivSelect.sail_r_mideleg s = D)
    (Hms : ST.register_lookup IrqEquivSelect.sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (HrunMip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hpm : irq_pending_m ip M D = pm)
    (Hps : irq_pending_s ip M D = ps) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet ST.Machine) s
    (irq_get_pending_result true false pm ps) s tr.
Proof.
  destruct (Ext_S_true_runs fallback s
    (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) eq_refl HS)
    as [trS HrunS].
  destruct (Ext_H_false_runs fallback s) as [trH HrunH].
  destruct (machine_mie_latch_runs fallback s MS Hms HMIE) as [trM HM].
  destruct (machine_sie_latch_runs fallback s) as [trSI HSI].
  destruct (machine_vsie_latch_runs fallback s) as [trV HV].
  eapply getPendingSet_msu_runs with (M := M) (D := D) (ip := ip) (pm := pm) (ps := ps)
      (mIE := true) (sIE := false);
    eauto.
Qed.

Lemma getPendingSet_user_runs fallback s M D ip pm ps
    (Hmie : ST.register_lookup SailIrqUpdate.r_mie s = M)
    (Hmieneq : @eq_vec 64 M SailIrqUpdate.sail_zero64 = false)
    (Hmideleg : ST.register_lookup IrqEquivSelect.sail_r_mideleg s = D)
    (HrunS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_H) s false s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hpm : irq_pending_m ip M D = pm)
    (Hps : irq_pending_s ip M D = ps) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet ST.User) s
    (irq_get_pending_result true true pm ps) s tr.
Proof.
  destruct (user_irq_latches_runs fallback s)
    as [trM [trSI [trV [HM [HSI HV]]]]].
  eapply getPendingSet_msu_runs with (M := M) (D := D) (ip := ip) (pm := pm) (ps := ps)
      (mIE := true) (sIE := true);
    eauto.
Qed.

Lemma dispatchInterrupt_of_group_runs fallback s priv ip intr
    (Hset : exists tr, sail_run (with_registers fallback)
      (Sail.getPendingSet priv) s (Some (ip, priv)) s tr)
    (Hfind : Sail.findPendingInterrupt ip = Some intr) :
  exists tr, sail_run (with_registers fallback) (Sail.dispatchInterrupt priv) s
    (Some (intr, priv)) s tr.
Proof.
  destruct Hset as [tset Hset].
  unfold Sail.dispatchInterrupt.
  eapply bind_exists with (v := Some (ip, priv)) (s1 := s).
  - exact (ex_intro _ tset Hset).
  - cbn beta iota. rewrite Hfind. apply return_runs.
Qed.
