From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  IrqEquivTimer IrqEquivTimerProfile.

Definition sail_mip_with_signals s : mword 64 :=
  or_vec (ST.register_lookup r_mip s)
    (sail_supported_mask
      (sail_platform_input (ST.register_lookup r_sig_meip s)
        (ST.register_lookup r_sig_seip s) (ST.register_lookup r_sig_ssip s))).

Lemma sail_read_mip_with_signals fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s (sail_mip_with_signals s) s tr.
Proof.
  intro HS. unfold sail_mip_with_signals, sail_platform_input.
  pose proof (Ext_S_true_runs fallback s _ eq_refl HS) as Hs.
  eapply read_mip_expr_runs with (bS := true).
  - exact Hs.
  - eapply external_expr_runs with (bS := true); [exact Hs | |];
      apply read_reg_runs.
  - apply (ss_expr_runs fallback s true (ST.register_lookup r_sig_ssip s) Hs). apply read_reg_runs.
  - apply supported_mask_any_runs.
  - apply read_reg_runs.
Qed.

Definition sail_mip_stce s :=
  @eq_vec 1 (Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s)) ('b"1").

Definition mip_timer_bits s m hmt cm : mword 64 :=
  let bits := update_subrange_vec_dec m 7 7
    (Sail.bool_to_bit (Sail.zopz0zIzJ_u hmt cm)) in
  if sail_mip_stce s then
    update_subrange_vec_dec bits 5 5
      (Sail.bool_to_bit (Sail.zopz0zIzJ_u (ST.register_lookup r_stimecmp s) cm))
  else bits.

Lemma sail_timer_branch_exact fallback s m hmt cm :
  exists tr, sail_run (with_registers fallback) (sail_timer_branch m hmt cm)
    s (mip_timer_bits s m hmt cm) s tr.
Proof.
  unfold sail_timer_branch, mip_timer_bits.
  eapply bind_exists with (v := sail_mip_stce s) (s1 := s).
  - rewrite Sstc_true. unfold ST.Defs.and_boolM.
    eapply bind_exists with (v := true) (s1 := s); [apply return_runs |].
    cbn beta iota. unfold sail_mip_stce.
    eapply bind_exists; [apply read_reg_runs |].
    cbn beta. apply return_runs.
  - cbn beta iota. destruct (sail_mip_stce s).
    + eapply bind_exists; [apply read_reg_runs |]. cbn beta. apply return_runs.
    + apply return_runs.
Qed.

Definition sail_mip_before_callback s :=
  let msip := or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
    (ST.register_lookup r_sig_msip s) in
  let msi := update_subrange_vec_dec (ST.register_lookup r_mip s) 3 3 msip in
  let timers := mip_timer_bits s msi (ST.register_lookup r_mtimecmp s)
    (ST.register_lookup r_mtime s) in
  ST.register_set r_mip (sail_supported_mask timers) s.

Theorem sail_update_mip_with_signals fallback s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists tr, sail_run (with_registers fallback) (Sail.update_mip tt) s tt
    (sail_mip_before_callback s) tr.
Proof.
  intro HS. unfold Sail.update_mip.
  eapply bind_exists with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta zeta. eapply bind_exists with (v := ST.register_lookup r_mtime s) (s1 := s).
  { apply get_mtime_runs. }
  cbn beta zeta. eapply bind_exists with (v := ST.register_lookup r_mtimecmp s) (s1 := s).
  { apply get_mtimecmp_runs. }
  cbn beta zeta. eapply bind_exists with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta zeta.
  set (msip := or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
    (ST.register_lookup r_sig_msip s)).
  eapply bind_exists with (v := msip) (s1 := s).
  { apply msi_pending_runs. }
  cbn beta iota zeta. cbn [Sail.plat_have_clint].
  set (msi := update_subrange_vec_dec (ST.register_lookup r_mip s) 3 3 msip).
  set (timers := mip_timer_bits s msi (ST.register_lookup r_mtimecmp s)
    (ST.register_lookup r_mtime s)).
  eapply bind_exists with (v := timers) (s1 := s).
  { exact (sail_timer_branch_exact fallback s msi _ _). }
  cbn beta iota zeta. rewrite H_false.
  eapply bind_exists with (v := false) (s1 := s); [apply return_runs |].
  cbn beta iota zeta.
  eapply bind_exists with (v := timers) (s1 := s); [apply return_runs |].
  cbn beta iota zeta.
  eapply bind_exists with (v := sail_supported_mask timers) (s1 := s).
  { apply supported_mask_any_runs. }
  cbn beta iota zeta. unfold ST.Defs.bind0.
  set (s' := sail_mip_before_callback s).
  assert (Hs' : s' = ST.register_set r_mip (sail_supported_mask timers) s).
  { reflexivity. }
  eapply bind_exists with (v := ST.register_lookup r_mip s') (s1 := s').
  { eapply bind_exists with (v := tt) (s1 := s').
    - rewrite Hs'. apply write_reg_runs.
    - cbn beta. apply read_reg_runs. }
  cbn beta iota zeta. destruct (neq_vec (ST.register_lookup r_mip s)
      (ST.register_lookup r_mip s')).
  - eapply bind_exists with (s1 := s').
    + apply return_runs.
    + cbn beta zeta. eapply bind_exists with (v := sail_mip_with_signals s') (s1 := s').
      * apply sail_read_mip_with_signals. rewrite Hs'.
        now rewrite register_lookup_set_other by reflexivity.
      * cbn beta zeta. apply return_runs.
  - apply return_runs.
Qed.
