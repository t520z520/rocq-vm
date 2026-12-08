(** * Supervisor return preserves the terminal PMP configuration guard *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPostlude PCBridge XRegBridge MachineRegisterEquiv
  HartStateEquiv JumpAlignment Sv39Equiv TrapEquivProjection ClockBridge PrivEquiv_MretSret
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16RegisterFrame ScalarAccessBoardTraceRegisterFrame ScalarAccessMretSlot16Trace.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).


Local Notation xret_register_effects := ScalarAccessMretSlot16Trace.xret_register_effects.
Local Notation xret_guarded_read_mstatus_runs := ScalarAccessMretSlot16Trace.xret_guarded_read_mstatus_runs.
Local Notation xret_guarded_align_pc_noop_runs := ScalarAccessMretSlot16Trace.xret_guarded_align_pc_noop_runs.
Local Notation xret_guarded_run_forgets := ScalarAccessMretSlot16Trace.xret_guarded_run_forgets.
Local Notation xret_guarded_run_slot16_safe := ScalarAccessMretSlot16Trace.xret_guarded_run_slot16_safe.

Local Lemma xret_guarded_sail_misa_s_enabled_run s :
  bv_bit (ST.register_lookup sail_misa_reg s) 18 = true ->
  exists tr, sail_run (xret_register_effects) (Sail.currentlyEnabled ST.Ext_S)
    s true s tr.
Proof.
  intro Hs. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_S ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 18 18) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 18 18) ('b"1") = bv_bit w 18%N)
    by (intro w; mword1_bit_eq_vec 18%N).
  rewrite Hbit. unfold sail_misa_reg in Hs. rewrite Hs. constructor.
Qed.

Local Lemma xret_guarded_execute_sret s :
  (ST.register_lookup sail_priv_reg s = ST.Machine \/
   (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
    bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = false)) ->
  bv_bit (ST.register_lookup sail_misa_reg s) 18 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup sepc_reg s) ->
  let ms := ST.register_lookup mstatus_reg s in
  let spp := if bv_bit ms mstatus_SPP_bit then PrivS else PrivU in
  exists tr s',
    sail_run (xret_register_effects) (Sail.execute (ST.SRET tt))
      s Sail.RETIRE_SUCCESS s' tr.
Proof.
  intros Hpriv Hs Hal ms spp.
  change (Sail.execute (ST.SRET tt)) with (Sail.execute_SRET tt).
   unfold Sail.execute_SRET.
   destruct (xret_guarded_sail_misa_s_enabled_run s Hs) as [trs Htrs].
   set (prev_p := ST.register_lookup sail_priv_reg s).
   assert (Hleg : exists trl,
     sail_run (xret_register_effects)
       (match prev_p with
       | ST.User => ST.returnM true
       | ST.Supervisor =>
           ST.Defs.or_boolM
             (Sail.currentlyEnabled ST.Ext_S >>= fun w1 => ST.returnM (negb w1))
             (ST.Defs.read_reg mstatus_reg >>= fun w2 =>
              ST.returnM (eq_vec (Sail._get_Mstatus_TSR w2) ('b"1")))
       | ST.Machine => Sail.currentlyEnabled ST.Ext_S >>= fun w4 => ST.returnM (negb w4)
       | ST.VirtualUser => ST.returnM false
       | ST.VirtualSupervisor => ST.returnM false
       end)
      s false s trl).
   { unfold prev_p.
     destruct Hpriv as [Hm | [Hsup Htsr]].
     - eexists. rewrite Hm.
      eapply sail_run_bind; [exact Htrs |]. cbn. constructor.
     - eexists. rewrite Hsup.
      unfold ST.Defs.or_boolM.
      eapply sail_run_bind; [eapply sail_run_bind; [exact Htrs |] |].
      + cbn. constructor.
       + cbn. econstructor; [reflexivity |]. fold mstatus_reg.
         assert (Htsr_eq : forall w : mword 64, eq_vec (Sail._get_Mstatus_TSR w) ('b"1") = bv_bit w 22%N).
         { intro w. change (eq_vec (subrange_vec_dec w 22 22) ('b"1") = bv_bit w 22%N).
           mword1_bit_eq_vec 22%N. }
        rewrite Htsr_eq. unfold mstatus_TSR_bit in Htsr. rewrite Htsr. constructor. }
   destruct Hleg as [trl Htrl].
   assert (Hsvirt :
       (match prev_p with
       | ST.VirtualUser => ST.returnM true
       | ST.VirtualSupervisor =>
           ST.Defs.read_reg hstatus_reg >>= fun w6 =>
           ST.returnM (eq_vec (Sail._get_Hstatus_VTSR w6) ('b"1"))
       | _ => ST.returnM false
        end) = ST.returnM false).
   { unfold prev_p. destruct Hpriv as [Hm | [Hsup _]];
       [rewrite Hm | rewrite Hsup]; reflexivity. }
  set (hs' := update_subrange_vec_dec (ST.register_lookup hstatus_reg s) 7 7 ('b"0")).
  set (s1 := ST.register_set hstatus_reg hs' s).
  set (ms1 := bv_set_bit ms mstatus_SPP_bit false).
  set (ms2 := bv_set_bit ms1 mstatus_SIE_bit (bv_bit ms mstatus_SPIE_bit)).
  set (ms3 := bv_set_bit ms2 mstatus_SPIE_bit true).
  set (ms4 := bv_set_bit ms3 mstatus_MPRV_bit false).
  set (s2 := ST.register_set mstatus_reg ms1 s1).
  set (s3 := ST.register_set mstatus_reg ms2 s2).
  set (s4 := ST.register_set mstatus_reg ms3 s3).
  set (s5 := ST.register_set mstatus_reg ms4 s4).
  set (s6 := ST.register_set sail_priv_reg (sail_privilege_of spp) s5).
   destruct (xret_guarded_read_mstatus_runs s6) as [tr_rm [v_rm Hrm]].
  assert (Hal_s6 : epc_aligned (ST.register_lookup sail_misa_reg s6) (ST.register_lookup sepc_reg s6)).
  { unfold s6, s5, s4, s3, s2, s1.
    rewrite !register_lookup_set_other by reflexivity. exact Hal. }
  destruct (xret_guarded_align_pc_noop_runs s6 (ST.register_lookup sepc_reg s6) Hal_s6) as [tra Htra].
  set (s_final := put_sail_nextpc s6 (ST.register_lookup sepc_reg s6)).
  eexists. exists s_final.
  unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in prev_p.
     econstructor; [reflexivity |].
     fold prev_p.
     eapply sail_run_bind; [exact Htrl |].
     econstructor; [reflexivity |].
     lazymatch goal with
     | |- sail_run _ (?body >>= _) _ _ _ _ =>
         let E := fresh in
         assert (E : body = ST.returnM false) by exact Hsvirt;
         rewrite E
     end.
    cbn beta iota zeta.
    change (Sail.ext_check_xret_priv ST.Supervisor) with true. cbn iota.
    econstructor; [reflexivity |].
     fold prev_p.
    unfold Sail.inVirtualPrivilege.
    econstructor; [reflexivity |].
    assert (Hnv : Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) = false).
    { unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
      destruct Hpriv as [Hm | [Hsup _]]; [rewrite Hm | rewrite Hsup]; reflexivity. }
    rewrite Hnv. cbn iota.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
     change (Sail.currentlyEnabled ST.Ext_H) with (ST.returnM false).
     cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
     fold hstatus_reg mstatus_reg ms.
     assert (Hand0 : and_vec (Sail._get_Hstatus_SPV (ST.register_lookup hstatus_reg s)) (Sail.bool_to_bit false) = ('b"0")).
     { change (bv_and (Sail._get_Hstatus_SPV (ST.register_lookup hstatus_reg s))
         (Z_to_bv 1 0) = Z_to_bv 1 0).
       apply bv_eq. rewrite bv_and_unsigned.
       change (bv_unsigned (Z_to_bv 1 0)) with 0.
       rewrite Z.land_0_r. reflexivity. }
    rewrite Hand0.
    assert (Hnp :
      Sail.privLevel_bits_forwards (concat_vec ('b"0") (Sail._get_Mstatus_SPP ms), ('b"0")) =
      ST.returnM (sail_privilege_of spp)).
    { unfold spp.
      change (Sail._get_Mstatus_SPP ms) with (subrange_vec_dec ms 8 8).
      assert (Hspp_eq : eq_vec (subrange_vec_dec ms 8 8) ('b"1") = bv_bit ms mstatus_SPP_bit)
        by (unfold mstatus_SPP_bit; mword1_bit_eq_vec 8%N).
      destruct (bv_bit ms mstatus_SPP_bit) eqn:Hb.
      - assert (H1 : subrange_vec_dec ms 8 8 = ('b"1")) by (apply eq_vec_true_iff; exact Hspp_eq).
        rewrite H1. vm_compute. reflexivity.
      - assert (H0 : subrange_vec_dec ms 8 8 = ('b"0")).
        { apply eq_vec_false_iff in Hspp_eq.
          apply bv_eq.
          pose proof (bv_unsigned_in_range 1 (subrange_vec_dec ms 8 8)) as Hr.
          change (0 <= bv_unsigned (subrange_vec_dec ms 8 8) < 2) in Hr.
          destruct (Z.eq_dec (bv_unsigned (subrange_vec_dec ms 8 8)) 1) as [H1|H0];
            [exfalso; apply Hspp_eq; apply bv_eq; exact H1 | change (bv_unsigned ('b"0")) with 0; lia]. }
        rewrite H0. vm_compute. reflexivity. }
    rewrite Hnp. cbn beta iota zeta.
    econstructor; [reflexivity |].
    fold hstatus_reg. fold hs'.
    econstructor; [reflexivity |]. fold s1.
    econstructor; [reflexivity |].
    unfold s1. rewrite register_lookup_set_other by reflexivity. fold ms.
    assert (Hs1 : update_subrange_vec_dec ms 8 8 ('b"0") = ms1).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms mstatus_SPP_bit ('b"0")).
      unfold mstatus_SPP_bit; lia. }
    rewrite Hs1.
    econstructor; [reflexivity |]. fold s2.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    unfold s2, s1. rewrite register_lookup_set_same.
    assert (Hs2 : update_subrange_vec_dec ms1 1 1 (Sail._get_Mstatus_SPIE ms1) = ms2).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms1 mstatus_SIE_bit (eq_vec (Sail._get_Mstatus_SPIE ms1) ('b"1"))).
      - apply (update_slice_1_eq_bv_set_bit ms1 mstatus_SIE_bit (Sail._get_Mstatus_SPIE ms1)).
        unfold mstatus_SIE_bit; lia.
      - unfold ms2. f_equal.
         assert (Hb : eq_vec (Sail._get_Mstatus_SPIE ms1) ('b"1") = bv_bit ms1 5%N).
         { change (eq_vec (subrange_vec_dec ms1 5 5) ('b"1") = bv_bit ms1 5%N).
           mword1_bit_eq_vec 5%N. }
        rewrite Hb. unfold ms1.
        rewrite bv_bit_bv_set_bit by (unfold mstatus_SPP_bit; lia).
        cbn [N.eqb]. reflexivity. }
    rewrite Hs2.
    econstructor; [reflexivity |]. fold s3.
    econstructor; [reflexivity |].
    unfold s3. rewrite register_lookup_set_same.
    assert (Hs3 : update_subrange_vec_dec ms2 5 5 ('b"1") = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms2 mstatus_SPIE_bit ('b"1")).
      unfold mstatus_SPIE_bit; lia. }
    rewrite Hs3.
    econstructor; [reflexivity |]. fold s4.
    assert (Hcond : andb (Instances.generic_neq (sail_privilege_of spp) ST.Machine)
                         Sail.xret_clears_mstatus_mprv = true).
    { unfold spp. destruct (bv_bit ms mstatus_SPP_bit); reflexivity. }
    rewrite Hcond. cbn iota.
    econstructor; [reflexivity |].
    unfold s4. rewrite register_lookup_set_same.
    assert (Hs4 : update_subrange_vec_dec ms3 17 17 ('b"0") = ms4).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms3 mstatus_MPRV_bit ('b"0")).
      unfold mstatus_MPRV_bit; lia. }
    rewrite Hs4.
    econstructor; [reflexivity |]. fold s5.
    econstructor; [reflexivity |]. fold s6.
    cbn beta iota zeta.
    econstructor; [reflexivity |].
    unfold s6. rewrite register_lookup_set_same.
     change (Sail.xret_clear_dbltrp prev_p (sail_privilege_of spp)) with (ST.returnM tt).
    change (Sail.hartSupports ST.Ext_Zicfilp) with (ST.returnM false). cbn iota.
    assert (Hcsr1 : Sail.csr_name_map_backwards "mstatus" = ST.returnM (Z_to_bv 12 0x300))
      by (vm_compute; reflexivity).
    assert (Hcsr2 : Sail.csr_name_map_backwards "mstatush" = ST.returnM (Z_to_bv 12 0x310))
      by (vm_compute; reflexivity).
     rewrite Hcsr1, Hcsr2.
     cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
     eapply sail_run_bind with (m := Sail.read_mstatus tt); [exact Hrm |].
    cbn beta iota zeta.
    unfold ST.Defs.or_boolM.
    assert (Hnv_prev : Sail.privLevel_is_virtual prev_p = false).
     { unfold prev_p.
       unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
       destruct Hpriv as [Hm | [Hsup _]]; [rewrite Hm | rewrite Hsup]; reflexivity. }
     rewrite Hnv_prev. cbn iota.
     econstructor; [reflexivity |].
     unfold s6. rewrite register_lookup_set_same.
     change (Sail.xret_modifies_vsstatus prev_p (sail_privilege_of spp)) with (ST.returnM false).
    cbn beta iota zeta.
    change (Sail.currentlyEnabled ST.Ext_H) with (ST.returnM false). cbn iota.
    change (Sail.get_config_print_exception tt) with false.
    change Sail.plat_reservation_invalidate_on_xret with false.
     cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
    change (Sail.prepare_xret_target ST.Supervisor) with (Sail.get_xepc ST.Supervisor).
    unfold Sail.get_xepc.
    econstructor; [reflexivity |].
    fold sepc_reg.
    eapply sail_run_bind; [exact Htra |].
    unfold Sail.set_next_pc.
    econstructor; [reflexivity |].
    constructor.
Qed.

Lemma sail_execute_sret_slot16_safe s :
  (ST.register_lookup sail_priv_reg s = ST.Machine \/
   (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
    bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = false)) ->
  bv_bit (ST.register_lookup sail_misa_reg s) 18 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup sepc_reg s) ->
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.SRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hpriv Hs Halign.
  destruct (xret_guarded_execute_sret s Hpriv Hs Halign) as (tr & s' & Hrun).
  exists tr, s'. split.
  - now apply xret_guarded_run_forgets.
  - exact (xret_guarded_run_slot16_safe _ s Sail.RETIRE_SUCCESS s' tr Hrun).
Qed.
