(** * Slot 16 event safety for ordinary-privilege interrupt selection *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MachineRegisterEquiv
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull IrqEquivGetPendingSet
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessInterruptSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessReadMipSlot16Trace ScalarAccessPendingSetSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Notation slot16_run := ScalarAccessUpdateMipSlot16Trace.slot16_run.
Local Notation slot16_bind := ScalarAccessUpdateMipSlot16Trace.slot16_bind.
Local Notation slot16_return := ScalarAccessUpdateMipSlot16Trace.slot16_return.
Local Notation slot16_read := ScalarAccessUpdateMipSlot16Trace.slot16_read.

Local Ltac reduce_privilege_test :=
  match goal with
  | |- context[Instances.generic_eq ?a ?b] =>
      let answer := eval vm_compute in (Instances.generic_eq a b) in
      replace (Instances.generic_eq a b) with answer by reflexivity
  | |- context[Instances.generic_neq ?a ?b] =>
      let answer := eval vm_compute in (Instances.generic_neq a b) in
      replace (Instances.generic_neq a b) with answer by reflexivity
  end.

Local Lemma scalar_pmp_ordinary_latches fallback s pm :
  let priv := sail_privilege_of pm in
  (exists enabled, slot16_run fallback (irq_mie_latch priv) s enabled s) /\
  (exists enabled, slot16_run fallback (irq_sie_latch priv) s enabled s) /\
  slot16_run fallback (irq_vsie_latch priv) s false s.
Proof.
  cbn zeta. destruct pm as [| |].
  - split; [eexists|split; [eexists|]];
      unfold irq_mie_latch, irq_sie_latch, irq_vsie_latch, ST.Defs.or_boolM, ST.Defs.and_boolM;
      cbn [sail_privilege_of]; repeat reduce_privilege_test; cbn [orb].
    all: eapply slot16_bind with (v := false) (s1 := s);
      [eapply slot16_bind with (v := false) (s1 := s); apply slot16_return | apply slot16_return].
  - set (enabled := @eq_vec 1 (Sail._get_Mstatus_SIE
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1")).
    split; [exists true|split; [exists enabled|]];
      unfold irq_mie_latch, irq_sie_latch, irq_vsie_latch, ST.Defs.or_boolM, ST.Defs.and_boolM;
      cbn [sail_privilege_of]; repeat reduce_privilege_test; cbn [orb].
    1, 3: eapply slot16_bind with (v := false) (s1 := s);
      [eapply slot16_bind with (v := false) (s1 := s); apply slot16_return | apply slot16_return].
    eapply slot16_bind with (v := enabled) (s1 := s).
    + eapply slot16_bind with (v := true) (s1 := s); [apply slot16_return|].
      cbn beta iota. eapply slot16_bind; [apply slot16_read|].
      cbn beta. apply slot16_return.
    + cbn beta. destruct enabled; apply slot16_return.
  - destruct (ScalarAccessPendingSetSlot16Trace.scalar_pmp_machine_latches fallback s)
      as (Hm & Hs & Hv).
    split; [eexists; exact Hm|]. split; [eexists; exact Hs|exact Hv].
Qed.

Theorem sail_scalar_dispatch_ordinary_slot16_safe_trace board s mem pm result final trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt (sail_privilege_of pm))
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros HS Hrun.
  set (M := ST.register_lookup r_mie s).
  assert (Hexact : exists pending, slot16_run reject_effects
    (Sail.getPendingSet (sail_privilege_of pm)) s pending s).
  { destruct (@eq_vec 64 M sail_zero64) eqn:HM.
    - exists None. unfold Sail.getPendingSet.
      eapply slot16_bind with (v := M) (s1 := s); [apply slot16_read|].
      cbn beta. rewrite zeros64_eq, HM. cbn beta iota. apply slot16_return.
    - destruct (scalar_pmp_ordinary_latches reject_effects s pm) as
        ((mIE & Hml) & (sIE & Hsl) & Hvl).
      eexists. eapply ScalarAccessPendingSetSlot16Trace.slot16_pending_msu with (M := M)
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
