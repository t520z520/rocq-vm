(** * Configured symbolic Sail mstatus and sstatus legalization *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  BoardMstatusWriteProfile ScalarAccessStatusWriteSamples ScalarAccessSstatusWriteLift
  ScalarAccessMstatusWriteFields ScalarAccessMstatusWriteSd PrivEquiv_MretSret CsrEquiv_Mstatus.
From RocqVMProofs.SailEquiv Require SailPostlude CsrEquiv_PlainRw.

Import ListNotations.
Open Scope Z_scope.

Local Lemma configured_mstatus_mpp_slice value :
  Sail._get_Mstatus_MPP value = bv_extract 11 2 value.
Proof.
  unfold Sail._get_Mstatus_MPP, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

Local Lemma configured_status_and_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma configured_status_and_true (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM true) m = m.
Proof. reflexivity. Qed.

Theorem sail_configured_mstatus_legalize_run fallback s old value :
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  exists tr, sail_run (with_registers fallback) (Sail.legalize_mstatus old value) s
    (scalar_configured_mstatus_result old value (scalar_configured_mstatus_mpp value)) s tr.
Proof.
  intro Hmisa.
  destruct (sail_misa_s_enabled_run fallback s ltac:(rewrite Hmisa; reflexivity)) as (ts & HS).
  destruct (sail_misa_u_enabled_run fallback s ltac:(rewrite Hmisa; reflexivity)) as (tu & HU).
  destruct (sail_configured_status_virtual_memory fallback s Hmisa) as (tv & Hvm).
  destruct (sail_configured_status_nominal_privilege fallback s
    (Sail._get_Mstatus_MPP value) (Sail._get_Mstatus_MPP old) Hmisa) as (tp & Hp).
  assert (Hselected :
    (if bool_decide (bv_unsigned (Sail._get_Mstatus_MPP value) = 2)
      then Z_to_bv 2 0 else Sail._get_Mstatus_MPP value) = scalar_configured_mstatus_mpp value).
  { exact (f_equal (fun requested : bv 2 =>
      if bool_decide (bv_unsigned requested = 2) then Z_to_bv 2 0 else requested)
      (configured_mstatus_mpp_slice value)). }
  assert (Hnominal : sail_run (with_registers fallback)
    (Sail.legalize_nominal_privLevel (Sail._get_Mstatus_MPP value) (Sail._get_Mstatus_MPP old))
    s (scalar_configured_mstatus_mpp value) s tp).
  { rewrite <- Hselected. exact Hp. }
  assert (Hmdt : Sail.currentlyEnabled ST.Ext_Smdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hlpe : Sail.hartSupports ST.Ext_Zicfilp = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hhyper : Sail.currentlyEnabled ST.Ext_H = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hsdt : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hnotfalse : ST.not false = true) by reflexivity.
  unfold Sail.legalize_mstatus. cbn beta zeta.
  rewrite !Hmdt, !Hlpe, !Hhyper, !Hsdt.
  rewrite CsrEquiv_PlainRw.bind_returnM_m. cbn beta iota zeta.
  repeat first [progress rewrite configured_status_and_false | progress rewrite configured_status_and_true
    | progress rewrite CsrEquiv_PlainRw.bind_returnM_m | progress rewrite Hnotfalse | progress cbn beta iota zeta].
  eexists.
  repeat first [progress rewrite CsrEquiv_PlainRw.bind_returnM_m
    | progress rewrite Hnotfalse | progress cbn beta iota zeta
    | eapply sail_run_bind; [exact HS |]
    | eapply sail_run_bind; [exact HU |]
    | eapply sail_run_bind; [exact Hvm |]
    | eapply sail_run_bind; [exact Hnominal |]].
  constructor.
Qed.

Theorem sail_configured_mstatus_legalize_agrees fallback s old value :
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  mstatus_configured_fixed_fields old ->
  exists tr, sail_run (with_registers fallback) (Sail.legalize_mstatus old value) s
    (legalize_mstatus old value) s tr.
Proof.
  intros Hmisa Hold. rewrite <- sail_configured_mstatus_result_agrees by exact Hold.
  now apply sail_configured_mstatus_legalize_run.
Qed.

Theorem sail_configured_sstatus_legalize_agrees fallback s old value :
  ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa ->
  mstatus_configured_fixed_fields old ->
  bv_unsigned (bv_extract 11 2 old) <> 2 ->
  exists tr, sail_run (with_registers fallback) (Sail.legalize_sstatus old value false) s
    (sstatus_write_val old value) s tr.
Proof.
  intros Hmisa Hfixed Hmpp.
  apply sail_configured_sstatus_legalize_using_mstatus; try assumption.
  now apply sail_configured_mstatus_legalize_agrees.
Qed.
