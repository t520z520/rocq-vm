(** * Slot 16 event safety for updating interrupt-pending bits *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailIrqUpdate IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessTryStepSlot16Trace ScalarAccessReadMipSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Definition slot16_run {A} fallback (m : ST.M A) s v s' :=
  exists tr, sail_run (with_registers fallback) m s v s' tr /\
    Forall scalar_pmp_slot16_event_safe tr.

Local Lemma slot16_bind {A B} fallback (m : ST.M A) (k : A -> ST.M B)
    s v s1 r s2 :
  slot16_run fallback m s v s1 ->
  slot16_run fallback (k v) s1 r s2 ->
  slot16_run fallback (ST.Defs.bind m k) s r s2.
Proof.
  intros (t1 & H1 & Hsafe1) (t2 & H2 & Hsafe2).
  exists (t1 ++ t2)%list. split.
  - eapply sail_run_bind; eassumption.
  - now apply Forall_app.
Qed.

Local Lemma slot16_return {A} fallback s (v : A) :
  slot16_run fallback (ST.returnM v) s v s.
Proof. exists []. split; constructor. Qed.

Local Lemma slot16_read fallback s r :
  slot16_run fallback (ST.Defs.read_reg r) s (ST.register_lookup r s) s.
Proof. apply ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe. Qed.

Local Ltac reduce_regs :=
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM
       ST.Defs.or_boolM ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg].

Local Lemma slot16_get_mtime_runs fallback s :
  slot16_run fallback (Sail.get_mtime tt) s
    (ST.register_lookup r_mtime s) s.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 4%nat).
    cbn [Sail.get_mtime Sail.clint_get_mtime Sail.plat_have_clint];
    reduce_regs; reflexivity.
  - repeat constructor.
Qed.

Local Lemma slot16_get_mtimecmp_runs fallback s :
  slot16_run fallback (Sail.get_hart_mtimecmp tt) s
    (ST.register_lookup r_mtimecmp s) s.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 4%nat).
    cbn [Sail.get_hart_mtimecmp Sail.clint_get_hart_mtimecmp Sail.plat_have_clint];
    reduce_regs; reflexivity.
  - repeat constructor.
Qed.

Local Lemma slot16_msi_pending_runs fallback s :
  slot16_run fallback
    (Sail.machine_software_interrupt_pending tt) s
    (or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
            (ST.register_lookup r_sig_msip s)) s.
Proof.
  eexists. split.
  - eapply run_sail_sound with (fuel := 8%nat).
    cbn [Sail.machine_software_interrupt_pending
       Sail.clint_machine_software_interrupt_pending
       Sail.sig_machine_software_interrupt_pending
       Sail.plat_have_clint Sail.plat_have_sig]; reduce_regs; reflexivity.
  - repeat constructor.
Qed.

Local Lemma slot16_timer_branch_exact fallback s m hmt cm :
  slot16_run fallback (sail_timer_branch m hmt cm)
    s (mip_timer_bits s m hmt cm) s.
Proof.
  unfold sail_timer_branch, mip_timer_bits.
  eapply slot16_bind with (v := sail_mip_stce s) (s1 := s).
  - rewrite Sstc_true. unfold ST.Defs.and_boolM.
    eapply slot16_bind with (v := true) (s1 := s); [apply slot16_return |].
    cbn beta iota. unfold sail_mip_stce.
    eapply slot16_bind; [apply slot16_read |].
    cbn beta. apply slot16_return.
  - cbn beta iota. destruct (sail_mip_stce s).
    + eapply slot16_bind; [apply slot16_read |]. cbn beta. apply slot16_return.
    + apply slot16_return.
Qed.

Theorem sail_update_mip_slot16_safe_run fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  slot16_run fallback (Sail.update_mip tt) s tt
    (sail_mip_before_callback s).
Proof.
  intro HS. unfold Sail.update_mip.
  eapply slot16_bind with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply slot16_read. }
  cbn beta zeta. eapply slot16_bind with (v := ST.register_lookup r_mtime s) (s1 := s).
  { apply slot16_get_mtime_runs. }
  cbn beta zeta. eapply slot16_bind with (v := ST.register_lookup r_mtimecmp s) (s1 := s).
  { apply slot16_get_mtimecmp_runs. }
  cbn beta zeta. eapply slot16_bind with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply slot16_read. }
  cbn beta zeta.
  set (msip := or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
    (ST.register_lookup r_sig_msip s)).
  eapply slot16_bind with (v := msip) (s1 := s).
  { apply slot16_msi_pending_runs. }
  cbn beta iota zeta. cbn [Sail.plat_have_clint].
  set (msi := update_subrange_vec_dec (ST.register_lookup r_mip s) 3 3 msip).
  set (timers := mip_timer_bits s msi (ST.register_lookup r_mtimecmp s)
    (ST.register_lookup r_mtime s)).
  eapply slot16_bind with (v := timers) (s1 := s).
  { exact (slot16_timer_branch_exact fallback s msi _ _). }
  cbn beta iota zeta. rewrite H_false.
  eapply slot16_bind with (v := false) (s1 := s); [apply slot16_return |].
  cbn beta iota zeta.
  eapply slot16_bind with (v := timers) (s1 := s); [apply slot16_return |].
  cbn beta iota zeta.
  eapply slot16_bind with (v := sail_supported_mask timers) (s1 := s).
  { rewrite ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_supported_mask. apply slot16_return. }
  cbn beta iota zeta. unfold ST.Defs.bind0.
  set (s' := sail_mip_before_callback s).
  assert (Hs' : s' = ST.register_set r_mip (sail_supported_mask timers) s).
  { reflexivity. }
  eapply slot16_bind with (v := ST.register_lookup r_mip s') (s1 := s').
  { eapply slot16_bind with (v := tt) (s1 := s').
    - rewrite Hs'. eexists. split.
      + eapply run_sail_sound with (fuel := 2%nat); reduce_regs; reflexivity.
      + repeat constructor.
    - cbn beta. apply slot16_read. }
  cbn beta iota zeta. destruct (neq_vec (ST.register_lookup r_mip s)
      (ST.register_lookup r_mip s')).
  - eapply slot16_bind with (s1 := s').
    + apply slot16_return.
    + cbn beta zeta. eapply slot16_bind with (v := sail_mip_with_signals s') (s1 := s').
      * apply sail_read_mip_with_signals_slot16_safe_run. rewrite Hs'.
        now rewrite register_lookup_set_other by reflexivity.
      * cbn beta zeta. apply slot16_return.
  - apply slot16_return.
Qed.

Corollary sail_scalar_update_mip_slot16_safe_trace board s mem result final trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros HS Hrun.
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS) as (expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.
