(** * Slot 16 event safety for machine-mode pending interrupt selection *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivGetPendingSet
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessInterruptSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessReadMipSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Notation slot16_run := ScalarAccessUpdateMipSlot16Trace.slot16_run.
Local Notation slot16_bind := ScalarAccessUpdateMipSlot16Trace.slot16_bind.
Local Notation slot16_return := ScalarAccessUpdateMipSlot16Trace.slot16_return.
Local Notation slot16_read := ScalarAccessUpdateMipSlot16Trace.slot16_read.

Local Lemma scalar_pmp_machine_latches fallback s :
  slot16_run fallback (irq_mie_latch ST.Machine) s
    (@eq_vec 1 (Sail._get_Mstatus_MIE
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1")) s /\
  slot16_run fallback (irq_sie_latch ST.Machine) s false s /\
  slot16_run fallback (irq_vsie_latch ST.Machine) s false s.
Proof.
  split.
  - unfold irq_mie_latch, ST.Defs.or_boolM, ST.Defs.and_boolM.
    replace (Instances.generic_eq ST.Machine ST.Machine) with true by reflexivity.
    replace (Instances.generic_neq ST.Machine ST.Machine) with false by reflexivity.
    eapply slot16_bind with (v :=
      @eq_vec 1 (Sail._get_Mstatus_MIE
        (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1")) (s1 := s).
    + eapply slot16_bind with (v := true) (s1 := s); [apply slot16_return|].
      cbn beta iota. eapply slot16_bind; [apply slot16_read|].
      cbn beta. apply slot16_return.
    + cbn beta.
      destruct (@eq_vec 1 (Sail._get_Mstatus_MIE
        (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1"));
        apply slot16_return.
  - split.
    + unfold irq_sie_latch, ST.Defs.or_boolM, ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.Machine ST.Supervisor) with false by reflexivity.
      eapply slot16_bind with (v := false) (s1 := s).
      * eapply slot16_bind with (v := false) (s1 := s); apply slot16_return.
      * apply slot16_return.
    + unfold irq_vsie_latch, ST.Defs.or_boolM, ST.Defs.and_boolM.
      replace (Instances.generic_eq ST.Machine ST.VirtualSupervisor) with false by reflexivity.
      eapply slot16_bind with (v := false) (s1 := s).
      * eapply slot16_bind with (v := false) (s1 := s); apply slot16_return.
      * apply slot16_return.
Qed.


Local Lemma slot16_pending_msu fallback s priv M D ip pm ps mIE sIE
    (HrunS : slot16_run fallback
      (Sail.currentlyEnabled ST.Ext_S) s true s)
    (HrunH : slot16_run fallback
      (Sail.currentlyEnabled ST.Ext_H) s false s)
    (HrunMip : slot16_run fallback
      (Sail.read_mip ST.IncludePlatformInterrupts) s ip s)
    (Hmie : ST.register_lookup SailIrqUpdate.r_mie s = M)
    (Hmieneq : @eq_vec 64 M SailIrqUpdate.sail_zero64 = false)
    (Hmideleg : ST.register_lookup IrqEquivSelect.sail_r_mideleg s = D)
    (Hpm : irq_pending_m ip M D = pm)
    (Hps : irq_pending_s ip M D = ps)
    (HmLatch : slot16_run fallback
      (irq_mie_latch priv) s mIE s)
    (HsLatch : slot16_run fallback
      (irq_sie_latch priv) s sIE s)
    (HvLatch : slot16_run fallback
      (irq_vsie_latch priv) s false s) :
  slot16_run fallback (Sail.getPendingSet priv) s
    (irq_get_pending_result mIE sIE pm ps) s.
Proof.
  unfold Sail.getPendingSet.
  eapply slot16_bind with (v := M) (s1 := s).
  { rewrite <- Hmie. apply slot16_read. }
  cbn beta. rewrite zeros64_eq, Hmieneq. cbn beta iota.
  eapply slot16_bind with (v := true) (s1 := s); [exact HrunS|].
  cbn beta.
  eapply slot16_bind with (v := D) (s1 := s).
  { rewrite <- Hmideleg. apply slot16_read. }
  cbn beta.
  eapply slot16_bind with (v := false) (s1 := s); [exact HrunH|].
  cbn beta.
  eapply slot16_bind with (v := SailIrqUpdate.sail_zero64) (s1 := s).
  { cbn beta. apply slot16_return. }
  cbn beta.
  eapply slot16_bind with (v := ip) (s1 := s); [exact HrunMip|].
  cbn beta.
  eapply slot16_bind with (v := M) (s1 := s); [rewrite <- Hmie; apply slot16_read|].
  cbn beta iota.
  eapply slot16_bind with (v := mIE) (s1 := s); [exact HmLatch|].
  cbn beta iota.
  eapply slot16_bind with (v := sIE) (s1 := s); [exact HsLatch|].
  cbn beta iota.
  eapply slot16_bind with (v := false) (s1 := s); [exact HvLatch|].
  cbn beta iota zeta. rewrite ?zeros64_eq, IrqEquivGetPendingSet.mask_no_hideleg.
  fold (irq_pending_m ip M D) (irq_pending_s ip M D).
  rewrite Hpm, Hps. apply slot16_return.
Qed.

Theorem sail_scalar_dispatch_machine_slot16_safe_trace board s mem result final trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt ST.Machine)
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros HS Hrun.
  set (M := ST.register_lookup r_mie s).
  assert (Hexact : exists pending, slot16_run reject_effects (Sail.getPendingSet ST.Machine) s pending s).
  { destruct (@eq_vec 64 M sail_zero64) eqn:HM.
    - exists None. unfold Sail.getPendingSet.
      eapply slot16_bind with (v := M) (s1 := s); [apply slot16_read|].
      cbn beta. rewrite zeros64_eq, HM. cbn beta iota. apply slot16_return.
    - destruct (scalar_pmp_machine_latches reject_effects s) as (Hml & Hsl & Hvl).
      eexists. eapply slot16_pending_msu with (M := M)
        (D := ST.register_lookup IrqEquivSelect.sail_r_mideleg s)
        (ip := sail_mip_with_signals s).
      + exact (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs _ _ HS).
      + rewrite H_false. apply slot16_return.
      + now apply sail_read_mip_with_signals_slot16_safe_run.
      + reflexivity.
      + exact HM.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact Hml.
      + exact Hsl.
      + exact Hvl. }
  destruct Hexact as (pending & pending_trace & Hpending & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpending) as Hphysical.
  eapply sail_scalar_dispatch_from_pending_slot16_safe_trace; eassumption.
Qed.
