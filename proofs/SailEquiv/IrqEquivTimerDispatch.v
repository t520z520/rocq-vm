(* Timer materialization followed by the actual generated Sail interrupt
   dispatch on the post-update state.

   The timer update from IrqEquivTimer is composed with a real
   [getPendingSet]/[dispatchInterrupt ST.Machine] run.  The machine pending
   mask is checked with all relevant priority bits:
   - bit 7 is set (MTIP),
   - bits 11 and 3 are clear (no MEIP/MSIP materialization),
   so the generated dispatch selects [I_M_Timer].

   Bit 11 is cleared from the explicit external MEIP source assumption;
   bit 3 is cleared by the post-update mip frame.  MIE, mstatus, and mideleg
   are transported from the initial state by register-frame lemmas.  Hideleg
   is irrelevant to the machine pending set and remains an explicit
   read-or-zero run premise.  This is selection/dispatch only: no trap entry,
   PC, mepc, mcause, or mstatus write is involved. *)

From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate IrqEquivSelect IrqEquivTimer.
Open Scope Z_scope.

Lemma external_expr_bit11 (meip seip : mword 1) :
  bv_bit (sail_external_expr meip seip) 11 = bv_bit meip 0.
Proof.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  destruct meip as [u Hu]; destruct seip as [w Hw]; simpl in *.
  change (0 <= u < 2) in Hm. change (0 <= w < 2) in Hs.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; subst u; subst w;
    vm_compute; reflexivity.
Qed.

Lemma external_expr_bit3 (meip seip : mword 1) :
  bv_bit (sail_external_expr meip seip) 3 = false.
Proof.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  destruct meip as [u Hu]; destruct seip as [w Hw]; simpl in *.
  change (0 <= u < 2) in Hm. change (0 <= w < 2) in Hs.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; subst u; subst w;
    vm_compute; reflexivity.
Qed.

Lemma platform_input_b_bit11 (bS : bool) (meip seip ss : mword 1) :
  bv_bit (sail_platform_input_b bS meip seip ss) 11 = bv_bit meip 0.
Proof.
  unfold sail_platform_input_b, sail_ss_expr.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  pose proof (bv_unsigned_in_range 1 ss) as Hss.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  change (0 <= bv_unsigned ss < 2) in Hss.
  destruct meip as [u Hu]; destruct seip as [w Hw]; destruct ss as [z Hz]; simpl in *;
    change (0 <= u < 2) in Hm; change (0 <= w < 2) in Hs; change (0 <= z < 2) in Hss.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  assert (Hcz : z = 0 \/ z = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; destruct Hcz as [Hcz|Hcz];
    destruct bS; subst u; subst w; subst z; vm_compute; reflexivity.
Qed.

Lemma platform_input_b_bit3 (bS : bool) (meip seip ss : mword 1) :
  bv_bit (sail_platform_input_b bS meip seip ss) 3 = false.
Proof.
  unfold sail_platform_input_b, sail_ss_expr.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  pose proof (bv_unsigned_in_range 1 ss) as Hss.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  change (0 <= bv_unsigned ss < 2) in Hss.
  destruct meip as [u Hu]; destruct seip as [w Hw]; destruct ss as [z Hz]; simpl in *;
    change (0 <= u < 2) in Hm; change (0 <= w < 2) in Hs; change (0 <= z < 2) in Hss.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  assert (Hcz : z = 0 \/ z = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; destruct Hcz as [Hcz|Hcz];
    destruct bS; subst u; subst w; subst z; vm_compute; reflexivity.
Qed.


Lemma sail_supported_mask_bit11 (i : mword 64) :
  bv_bit (sail_supported_mask i) 11 = bv_bit i 11.
Proof.
  unfold sail_supported_mask.
  rewrite bv_bit_and_vec.
  replace (bv_bit sail_platform_mask 11) with true by (vm_compute; reflexivity).
  rewrite andb_true_l. reflexivity.
Qed.
Lemma sail_supported_mask_bit3 (i : mword 64) :
  bv_bit (sail_supported_mask i) 3 = bv_bit i 3.
Proof.
  unfold sail_supported_mask.
  rewrite bv_bit_and_vec.
  replace (bv_bit sail_platform_mask 3) with true by (vm_compute; reflexivity).
  rewrite andb_true_l. reflexivity.
Qed.

Lemma sail_timer_word_bit3 : bv_bit sail_timer_word 3 = false.
Proof. rewrite sail_timer_word_eq. vm_compute. reflexivity. Qed.
Lemma sail_timer_word_bit11 : bv_bit sail_timer_word 11 = false.
Proof. rewrite sail_timer_word_eq. vm_compute. reflexivity. Qed.

Lemma bv_bit_not_vec_zero_7 : bv_bit (not_vec sail_zero64) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bv_bit_not_vec_zero_11 : bv_bit (not_vec sail_zero64) 11 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bv_bit_not_vec_zero_3 : bv_bit (not_vec sail_zero64) 3 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma read_mip_post_timer_bits_runs fallback s' bS meip seip ss0
    (Hmip' : ST.register_lookup r_mipt s' = sail_timer_word)
    (Hmeip0 : bv_bit meip 0 = false)
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s' bS s' tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip) s' meip s' tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0")) s' seip s' tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip) s' ss0 s' tr) :
  exists ip tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s' ip s' tr /\
    bv_bit ip 7 = true /\ bv_bit ip 11 = false /\ bv_bit ip 3 = false.
Proof.
  destruct (external_expr_runs fallback s' bS meip seip
    HrunS HrunMeip HrunSeip) as [trE Hext].
  destruct (ss_expr_runs fallback s' bS ss0 HrunS HrunSsip) as [trSS Hss].
  set (plat := sail_supported_mask (sail_platform_input_b bS meip seip ss0)).
  assert (Hmask : exists tr, sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask
        (Sail._update_Minterrupts_SSI (sail_external_expr meip seip)
          (sail_ss_expr bS ss0))) s' plat s' tr).
  { change (exists tr, sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask (sail_platform_input_b bS meip seip ss0))
      s' plat s' tr).
    apply supported_mask_any_runs. }
  destruct Hmask as [trM HmaskRun].
  assert (Hmrun : exists tr, sail_run (with_registers fallback)
      (ST.Defs.read_reg r_mipt) s' (ST.register_lookup r_mipt s') s' tr)
    by apply read_reg_runs.
  destruct (read_mip_expr_runs fallback s' bS
    (sail_external_expr meip seip) (sail_ss_expr bS ss0) plat
    (ST.register_lookup r_mipt s')
    HrunS (ex_intro _ trE Hext) (ex_intro _ trSS Hss)
    (ex_intro _ trM HmaskRun) Hmrun)
    as [tr Hrun].
  exists (or_vec (ST.register_lookup r_mipt s') plat), tr.
  split; [exact Hrun|].
  assert (Hplat7 : bv_bit plat 7 = false).
  { unfold plat. rewrite (sail_supported_mask_bit7 (sail_platform_input_b bS meip seip ss0)).
    apply platform_input_b_bit7. }
  assert (Hplat11 : bv_bit plat 11 = bv_bit meip 0).
  { unfold plat. rewrite (sail_supported_mask_bit11 (sail_platform_input_b bS meip seip ss0)).
    apply platform_input_b_bit11. }
  assert (Hplat3 : bv_bit plat 3 = false).
  { unfold plat. rewrite (sail_supported_mask_bit3 (sail_platform_input_b bS meip seip ss0)).
    apply platform_input_b_bit3. }
  split.
  - rewrite bv_bit_or_vec, Hmip', sail_timer_word_bit7, Hplat7. reflexivity.
  - split.
    + rewrite bv_bit_or_vec, Hmip', sail_timer_word_bit11, Hplat11, Hmeip0. reflexivity.
    + rewrite bv_bit_or_vec, Hmip', sail_timer_word_bit3, Hplat3. reflexivity.
Qed.

Lemma neq_zero_of_bit7 (x : mword 64) (H : bv_bit x 7 = true) :
  neq_vec x sail_zero64 = true.
Proof.
  unfold neq_vec.
  apply negb_true_iff.
  apply eq_vec_false_iff.
  intro Hx. subst x. vm_compute in H. discriminate H.
Qed.

Lemma eq_zero_false_of_bit7 (x : mword 64) (H : bv_bit x 7 = true) :
  @eq_vec 64 x sail_zero64 = false.
Proof.
  apply eq_vec_false_iff.
  intro Hx. subst x. vm_compute in H. discriminate H.
Qed.

Definition sail_raw_mideleg (bS : bool) :
    ST.M (ST.type_of_register sail_r_mideleg) :=
  match bS as b return ST.M (ST.type_of_register sail_r_mideleg) with
  | true => ST.Defs.read_reg sail_r_mideleg
  | false => ST.returnM sail_zero64
  end.
Definition sail_raw_hideleg (bH : bool) :
    ST.M (ST.type_of_register sail_r_hideleg) :=
  match bH as b return ST.M (ST.type_of_register sail_r_hideleg) with
  | true => ST.Defs.read_reg sail_r_hideleg
  | false => ST.returnM sail_zero64
  end.
Lemma sail_raw_mideleg_eq bS :
  sail_raw_mideleg bS =
  (if bS then ST.Defs.read_reg sail_r_mideleg else ST.returnM sail_zero64).
Proof. destruct bS; reflexivity. Qed.
Lemma sail_raw_hideleg_eq bH :
  sail_raw_hideleg bH =
  (if bH then ST.Defs.read_reg sail_r_hideleg else ST.returnM sail_zero64).
Proof. destruct bH; reflexivity. Qed.

Lemma read_mideleg_zero_runs fallback s bS
    (Hmd : ST.register_lookup sail_r_mideleg s = sail_zero64) :
  exists tr, sail_run (with_registers fallback)
    (sail_raw_mideleg bS) s sail_zero64 s tr.
Proof.
  unfold sail_raw_mideleg. destruct bS.
  - destruct (read_reg_runs fallback s sail_r_mideleg) as [tr H].
    exists tr. rewrite Hmd in H. exact H.
  - apply return_runs.
Qed.

Lemma dispatch_after_timer_runs fallback s' bS bH M MS
    meip seip ss0 (dH : ST.type_of_register sail_r_hideleg)
    (Hmip' : ST.register_lookup r_mipt s' = sail_timer_word)
    (Hmeip0 : bv_bit meip 0 = false)
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s' bS s' tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_H) s' bH s' tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip) s' meip s' tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0")) s' seip s' tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip) s' ss0 s' tr)
    (Hmie : ST.register_lookup r_mie s' = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s' = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s' = sail_zero64)
    (HrunHd : exists tr, sail_run (with_registers fallback)
       (sail_raw_hideleg bH) s' dH s' tr) :
  exists (ipm : mword 64), exists trD,
    sail_run (with_registers fallback) (Sail.dispatchInterrupt ST.Machine) s'
      (Some (ST.I_M_Timer, ST.Machine)) s' trD /\
    bv_bit ipm 7 = true /\ bv_bit ipm 11 = false /\ bv_bit ipm 3 = false.
Proof.
  destruct (read_mip_post_timer_bits_runs fallback s' bS meip seip ss0
    Hmip' Hmeip0 HrunS HrunMeip HrunSeip HrunSsip)
    as [ip [trR [Hread [Hip7 [Hip11 Hip3]]]]].
  set (ipm := and_vec (and_vec ip M) (not_vec sail_zero64)).
  assert (Hipm7 : bv_bit ipm 7 = true).
  { unfold ipm. rewrite bv_bit_and_vec, bv_bit_and_vec, Hip7, Hmie7,
      bv_bit_not_vec_zero_7. reflexivity. }
  assert (Hipm11 : bv_bit ipm 11 = false).
  { unfold ipm. rewrite bv_bit_and_vec, bv_bit_and_vec, Hip11,
      bv_bit_not_vec_zero_11. reflexivity. }
  assert (Hipm3 : bv_bit ipm 3 = false).
  { unfold ipm. rewrite bv_bit_and_vec, bv_bit_and_vec, Hip3,
      bv_bit_not_vec_zero_3. reflexivity. }
  assert (Hmti : sail_mti_only ipm).
  { unfold sail_mti_only. split.
    - rewrite sail_bit11. exact Hipm11.
    - split.
      + rewrite sail_bit3. exact Hipm3.
      + rewrite sail_bit7. exact Hipm7. }
  assert (Hpmneq : neq_vec ipm sail_zero64 = true)
    by (apply neq_zero_of_bit7; exact Hipm7).
  assert (Hmieneq : @eq_vec 64 M sail_zero64 = false)
    by (apply eq_zero_false_of_bit7; exact Hmie7).
  destruct (read_mideleg_zero_runs fallback s' bS Hmd) as [trD HrunD].
  rewrite sail_raw_mideleg_eq in HrunD.
  rewrite sail_raw_hideleg_eq in HrunHd.
  destruct (sail_machine_mti_dispatch_runs fallback s' bS bH dH ip M MS ipm
    HrunS HrunH (ex_intro _ trD HrunD) HrunHd (ex_intro _ trR Hread)
    Hmie Hmieneq Hms HMIE (eq_refl ipm) Hpmneq Hmti) as [tr Hdispatch].
  exists ipm, tr. split; [exact Hdispatch|].
  split; [exact Hipm7|]. split; assumption.
Qed.

Lemma timer_frame_mie s :
  ST.register_lookup r_mie (ST.register_set r_mip sail_timer_word s) =
  ST.register_lookup r_mie s.
Proof. apply register_lookup_set_other. reflexivity. Qed.
Lemma timer_frame_mstatus s :
  ST.register_lookup sail_r_mstatus (ST.register_set r_mip sail_timer_word s) =
  ST.register_lookup sail_r_mstatus s.
Proof. apply register_lookup_set_other. reflexivity. Qed.
Lemma timer_frame_mideleg s :
  ST.register_lookup sail_r_mideleg (ST.register_set r_mip sail_timer_word s) =
  ST.register_lookup sail_r_mideleg s.
Proof. apply register_lookup_set_other. reflexivity. Qed.

Theorem update_mip_timer_dispatch_runs
    fallback s bS bH M MS meip seip ss0
    (dH : ST.type_of_register sail_r_hideleg)
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip_sail : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S)
       (ST.register_set r_mip sail_timer_word s) bS
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_H)
       (ST.register_set r_mip sail_timer_word s) bH
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip)
       (ST.register_set r_mip sail_timer_word s) meip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0"))
       (ST.register_set r_mip sail_timer_word s) seip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip)
       (ST.register_set r_mip sail_timer_word s) ss0
       (ST.register_set r_mip sail_timer_word s) tr)
    (Hmeip0 : bv_bit meip 0 = false)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s = sail_zero64)
    (HrunHd : exists tr, sail_run (with_registers fallback)
       (sail_raw_hideleg bH)
       (ST.register_set r_mip sail_timer_word s) dH
       (ST.register_set r_mip sail_timer_word s) tr) :
  exists (ip : mword 64), exists (ipm : mword 64), exists trU trR trD,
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
    bv_bit ipm 11 = false /\ bv_bit ipm 3 = false.
Proof.
  destruct (read_mip_post_timer_bits_runs fallback
    (ST.register_set r_mip sail_timer_word s) bS meip seip ss0
    (ltac:(rewrite register_lookup_set_same; reflexivity))
    Hmeip0 HrunS HrunMeip HrunSeip HrunSsip)
    as [ip [trR [Hread [Hip7 [Hip11 Hip3]]]]].
  destruct (update_mip_timer_runs fallback s ip Hmip Hmsip_sail Hsig Htimer Hstce
    (ex_intro _ trR Hread)) as [trU Hupd].
  assert (Hmie' : ST.register_lookup r_mie
      (ST.register_set r_mip sail_timer_word s) = M).
  { rewrite timer_frame_mie. exact Hmie. }
  assert (Hms' : ST.register_lookup sail_r_mstatus
      (ST.register_set r_mip sail_timer_word s) = MS).
  { rewrite timer_frame_mstatus. exact Hms. }
  assert (Hmd' : ST.register_lookup sail_r_mideleg
      (ST.register_set r_mip sail_timer_word s) = sail_zero64).
  { rewrite timer_frame_mideleg. exact Hmd. }
  destruct (dispatch_after_timer_runs fallback
    (ST.register_set r_mip sail_timer_word s) bS bH M MS meip seip ss0 dH
    (ltac:(rewrite register_lookup_set_same; reflexivity))
    Hmeip0 HrunS HrunH HrunMeip HrunSeip HrunSsip
    Hmie' Hmie7 Hms' HMIE Hmd' HrunHd)
    as [ipm [trD [Hdispatch [Hipm7 [Hipm11 Hipm3]]]]].
  exists ip, ipm, trU, trR, trD. split; [exact Hupd|].
  split; [exact Hread|]. split; [exact Hdispatch|].
  split; [exact Hip7|]. split; [exact Hipm7|]. split; assumption.
Qed.
