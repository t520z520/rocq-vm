(* Timer MTI profile: concrete Sail materialization and dispatch paired with
   the handwritten MTI selection.

   This file removes the routine environment-read premises of
   IrqEquivTimerDispatch:
   - Ext_H is the actual configured disabled extension, so its run returns
     false without reading hideleg;
   - Ext_S is executed through its real misa.S-dependent check, not assumed
     to be a pure Ret true;
   - sig_meip/sig_seip/sig_ssip/hideleg runs are built from read_reg runs or
     the disabled-Ext_H zero branch;
   - MIE, mstatus, mideleg, and misa are transported to the post-update state
     by register-frame lemmas.

   The final theorem pairs the actual Sail update_mip/read_mip/dispatch MTI
   run with the handwritten MTI pending bit and selector.  Trap entry remains
   a separate obligation: no PC, mepc, mcause, mtval, or mstatus write is
   performed. *)

From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate IrqEquivSelect IrqEquivTimer IrqEquivTimerDispatch.
Open Scope Z_scope.

Definition sail_r_misa : ST.register := ST.R_bitvector_64 ST.misa.

Lemma assert_true_run {S} (handle : effect_handler_on S) (s : S) :
  sail_run handle
    (ST.Defs.assert_exp' (E:=ST.exception) true "recursion limit reached")
    s (@eq_refl bool true) s [].
Proof. cbn. econstructor. Qed.

Lemma Ext_S_true_runs fallback s M
    (Hmisa : ST.register_lookup sail_r_misa s = M)
    (HS : @eq_vec 1 (Sail._get_Misa_S M) ('b"1") = true) :
  exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr.
Proof.
  unfold Sail.currentlyEnabled. cbn. eexists.
  eapply SailRunNext with (v := ST.register_lookup sail_r_misa s) (s1 := s).
  - cbn [with_registers]. reflexivity.
  - cbn beta. rewrite Hmisa.
    assert (Heq : @eq_vec 1 (Sail._get_Misa_S M)
        (MachineWord.N_to_word 1 (1 + 0)) = true) by exact HS.
    rewrite Heq. cbn beta iota.
    replace (1 - 1 >=? 0) with true by (vm_compute; reflexivity).
    eapply sail_run_bind with (v := @eq_refl bool true) (s1 := s) (tr1 := []).
    + apply assert_true_run.
    + apply SailRunRet.
Qed.

Lemma Ext_H_false_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_H) s false s tr.
Proof.
  rewrite H_false. apply return_runs.
Qed.

Definition sail_raw_seip (bS : bool) :
    ST.M (ST.type_of_register r_sig_seip) :=
  match bS as b return ST.M (ST.type_of_register r_sig_seip) with
  | true => ST.Defs.read_reg r_sig_seip
  | false => ST.returnM ('b"0")
  end.
Lemma sail_raw_seip_eq bS :
  sail_raw_seip bS =
  (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0")).
Proof. destruct bS; reflexivity. Qed.
Lemma sail_raw_seip_runs fallback s bS :
  exists seip tr, sail_run (with_registers fallback)
    (sail_raw_seip bS) s seip s tr.
Proof.
  destruct bS; unfold sail_raw_seip.
  - destruct (read_reg_runs fallback s r_sig_seip) as [tr H].
    exists (ST.register_lookup r_sig_seip s), tr. exact H.
  - exists ('b"0"), []. apply SailRunRet.
Qed.

Lemma raw_hideleg_runs fallback s bH :
  exists dH tr, sail_run (with_registers fallback)
    (sail_raw_hideleg bH) s dH s tr.
Proof.
  destruct bH; unfold sail_raw_hideleg.
  - destruct (read_reg_runs fallback s sail_r_hideleg) as [tr H].
    exists (ST.register_lookup sail_r_hideleg s), tr. exact H.
  - exists sail_zero64, []. apply SailRunRet.
Qed.

Lemma timer_frame_misa s :
  ST.register_lookup sail_r_misa (ST.register_set r_mip sail_timer_word s) =
  ST.register_lookup sail_r_misa s.
Proof. apply register_lookup_set_other. reflexivity. Qed.

Lemma bv_bit_one_zero_0 : bv_bit ('b"0" : mword 1) 0 = false.
Proof. vm_compute. reflexivity. Qed.

Theorem update_mip_timer_dispatch_profile
    cs irqs mtime fallback s Misa M MS
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip_sail : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (Hmisa : ST.register_lookup sail_r_misa s = Misa)
    (HS : @eq_vec 1 (Sail._get_Misa_S Misa) ('b"1") = true)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s = sail_zero64)
    (Hsig_meip_zero :
       ST.register_lookup r_sig_meip (ST.register_set r_mip sail_timer_word s) = ('b"0"))
    (Hvm_MIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hmtip_rel : irq_mtip irqs =
      Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup r_mtime s))
    (Hvm_mie7 : bv_bit (csr_mie cs) 7 = true)
    (Hvm_meip : irq_meip irqs = false)
    (Hvm_msip : irq_msip irqs = false)
    (Hvm_d11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hvm_d3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hvm_d7 : bv_bit (csr_mideleg cs) 7 = false) :
  (exists (ip : mword 64), exists (ipm : mword 64), exists trU trR trD,
     sail_run (with_registers fallback) (Sail.update_mip tt) s tt
       (ST.register_set r_mip sail_timer_word s) trU /\
     sail_run (with_registers fallback) (Sail.read_mip ST.IncludePlatformInterrupts)
       (ST.register_set r_mip sail_timer_word s) ip
       (ST.register_set r_mip sail_timer_word s) trR /\
     sail_run (with_registers fallback) (Sail.dispatchInterrupt ST.Machine)
       (ST.register_set r_mip sail_timer_word s)
       (Some (ST.I_M_Timer, ST.Machine))
       (ST.register_set r_mip sail_timer_word s) trD /\
     bv_bit ip 7 = true /\ bv_bit ipm 7 = true /\
     bv_bit ipm 11 = false /\ bv_bit ipm 3 = false) /\
  bv_bit (pending_interrupts cs irqs mtime) 7 = true /\
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer.
Proof.
  set (s' := ST.register_set r_mip sail_timer_word s).
  assert (Hmisa' : ST.register_lookup sail_r_misa s' = Misa).
  { unfold s'. rewrite timer_frame_misa. exact Hmisa. }
  assert (Hmie' : ST.register_lookup r_mie s' = M).
  { unfold s'. rewrite timer_frame_mie. exact Hmie. }
  assert (Hms' : ST.register_lookup sail_r_mstatus s' = MS).
  { unfold s'. rewrite timer_frame_mstatus. exact Hms. }
  assert (Hmd' : ST.register_lookup sail_r_mideleg s' = sail_zero64).
  { unfold s'. rewrite timer_frame_mideleg. exact Hmd. }
  destruct (Ext_S_true_runs fallback s' Misa Hmisa' HS) as [trS HrunS].
  destruct (Ext_H_false_runs fallback s') as [trH HrunH].
  destruct (read_reg_runs fallback s' r_sig_meip) as [trMeip HrunMeip].
  destruct (sail_raw_seip_runs fallback s' true) as [seip [trSeip HrunSeip]].
  rewrite sail_raw_seip_eq in HrunSeip.
  destruct (read_reg_runs fallback s' r_sig_ssip) as [trSsip HrunSsip].
  destruct (raw_hideleg_runs fallback s' false) as [dH [trHd HrunHd]].
  assert (Hmeip0 : bv_bit (ST.register_lookup r_sig_meip s') 0 = false).
  { unfold s'. rewrite Hsig_meip_zero. apply bv_bit_one_zero_0. }
  subst s'.
  destruct (update_mip_timer_dispatch_runs fallback s true false M MS
    (ST.register_lookup r_sig_meip (ST.register_set r_mip sail_timer_word s)) seip
    (ST.register_lookup r_sig_ssip (ST.register_set r_mip sail_timer_word s)) dH
    Hmip Hmsip_sail Hsig Htimer Hstce
    (ex_intro _ trS HrunS) (ex_intro _ trH HrunH)
    (ex_intro _ trMeip HrunMeip) (ex_intro _ trSeip HrunSeip)
    (ex_intro _ trSsip HrunSsip) Hmeip0
    Hmie Hmie7 Hms HMIE Hmd (ex_intro _ trHd HrunHd))
    as [ip [ipm [trU [trR [trD [Hupd [Hread [Hdisp [Hip7 [Hipm7 [Hipm11 Hipm3]]]]]]]]]]].
  split.
  - exists ip, ipm, trU, trR, trD.
    repeat split; assumption.
  - split.
    + rewrite pending_bit7, Hmtip_rel, Htimer, Hvm_mie7. reflexivity.
    + apply timer_pending_selects_mti with (mtime := mtime).
      * exact Hvm_MIE.
      * rewrite Hmtip_rel, Htimer. reflexivity.
      * exact Hvm_mie7.
      * exact Hvm_meip.
      * exact Hvm_msip.
      * exact Hvm_d11.
      * exact Hvm_d3.
      * exact Hvm_d7.
Qed.
