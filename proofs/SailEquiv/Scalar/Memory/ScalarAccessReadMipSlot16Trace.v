(** * Slot 16 event safety for reading the platform-adjusted mip value *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailIrqUpdate IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  CsrEquiv_PlainRw
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessPmpSlot16Trace
  ScalarAccessTryStepSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_pmp_slot16_ext_s_runs fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S)
    s true s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro HS. unfold Sail.currentlyEnabled. cbn. eexists. split.
  - eapply SailRunNext with (v := ST.register_lookup sail_r_misa s) (s1 := s).
    + cbn [with_registers]. reflexivity.
    + cbn beta.
      assert (Heq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
          (MachineWord.N_to_word 1 (1 + 0)) = true) by exact HS.
      rewrite Heq. cbn beta iota.
      replace (1 - 1 >=? 0) with true by (vm_compute; reflexivity).
      eapply sail_run_bind with (v := @eq_refl bool true) (s1 := s) (tr1 := []).
      * apply assert_true_run.
      * apply SailRunRet.
  - repeat constructor.
Qed.

Local Lemma scalar_pmp_slot16_external_irq_runs fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.external_interrupts_pending (ST.register_lookup r_hgeie s))
    s (sail_external_expr (ST.register_lookup r_sig_meip s) (ST.register_lookup r_sig_seip s)) s tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro HS.
  destruct (scalar_pmp_slot16_ext_s_runs fallback s HS) as (ts & Hs & Hsafe_s).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s r_sig_meip)
    as (tm & Hm & Hsafe_m).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s r_sig_seip)
    as (te & He & Hsafe_e).
  eexists. split.
  - unfold Sail.external_interrupts_pending.
    cbn [Sail.plat_have_sig]. unfold Sail.sig_external_interrupts_pending.
    rewrite H_false.
    eapply sail_run_bind; [exact Hm|]. cbn beta iota.
    eapply sail_run_bind; [exact Hs|]. cbn beta iota.
    eapply sail_run_bind; [exact He|]. cbn beta iota.
    eapply sail_run_bind with (v := false); [constructor|]. cbn beta iota.
    eapply sail_run_bind with (v := false); [constructor|]. cbn beta iota.
    constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Local Lemma scalar_pmp_slot16_supported_mask i :
  Sail.supported_interrupts_mask i = ST.returnM (sail_supported_mask i).
Proof. unfold Sail.supported_interrupts_mask. rewrite Sscofpmf_false. reflexivity. Qed.

Theorem sail_read_mip_with_signals_slot16_safe_run fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s (sail_mip_with_signals s) s tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro HS.
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s r_hgeie)
    as (th & Hh & Hsafe_h).
  destruct (scalar_pmp_slot16_external_irq_runs fallback s HS) as (te & He & Hsafe_e).
  destruct (scalar_pmp_slot16_ext_s_runs fallback s HS) as (ts & Hs & Hsafe_s).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s r_sig_ssip)
    as (tp & Hp & Hsafe_p).
  destruct (ScalarAccessTryStepSlot16Trace.sail_read_reg_runs_safe fallback s r_mipt)
    as (tm & Hm & Hsafe_m).
  eexists. split.
  - unfold Sail.read_mip, sail_mip_with_signals, sail_platform_input.
    eapply sail_run_bind; [exact Hh|]. cbn beta.
    eapply sail_run_bind; [exact He|]. cbn beta.
    eapply sail_run_bind; [exact Hs|]. cbn beta iota.
    unfold Sail.supervisor_software_interrupt_pending.
    cbn [Sail.plat_have_sig].
    unfold Sail.sig_supervisor_software_interrupt_pending.
    eapply sail_run_bind; [exact Hp|]. cbn beta iota.
    rewrite scalar_pmp_slot16_supported_mask, bind_returnM_m.
    eapply sail_run_bind; [exact Hm|]. constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Corollary sail_scalar_read_mip_slot16_safe_trace board s mem result final trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.read_mip ST.IncludePlatformInterrupts)
    (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros HS Hrun.
  destruct (sail_read_mip_with_signals_slot16_safe_run reject_effects s HS) as (expected & Hexpected & Hsafe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.
