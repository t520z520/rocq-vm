(** * Machine return preserves the terminal PMP configuration guard *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPostlude PCBridge XRegBridge MachineRegisterEquiv
  HartStateEquiv JumpAlignment Sv39Equiv TrapEquivProjection ClockBridge PrivEquiv_MretSret
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16RegisterFrame ScalarAccessBoardTraceRegisterFrame.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).


(* The xRET proof runs with the regular register handler restricted only
   at writes to the packed PMP configuration register. *)
Local Definition xret_cfg_write T (oc : SI.outcome (fun _ => ST.exception) T) : bool :=
  match oc with
  | SI.RegWrite r _ _ => ST.register_beq r (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)
  | _ => false
  end.

Local Definition xret_register_effects : effect_handler :=
  fun T oc s =>
    if xret_cfg_write T oc then None else with_registers reject_effects T oc s.

Local Lemma xret_guarded_run_forgets {A} (program : ST.M A) s answer s' trace :
  sail_run xret_register_effects program s answer s' trace ->
  sail_run (with_registers reject_effects) program s answer s' trace.
Proof.
  induction 1 as [|T oc k s0 v s1 r s2 tr He Hk IH]; [constructor|].
  econstructor; [|exact IH].
  unfold xret_register_effects in He.
  destruct (xret_cfg_write T oc); [discriminate|exact He].
Qed.

Local Lemma xret_guarded_run_slot16_safe {A} (program : ST.M A) s answer s' trace :
  sail_run xret_register_effects program s answer s' trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  induction 1 as [|T oc k s0 v s1 r s2 tr He Hk IH]; [constructor|].
  constructor; [|exact IH].
  apply scalar_pmp_configuration_frame_implies_slot16_event_safe.
  destruct oc; cbn [sail_event_preserves_pmp_configuration sail_event_preserves_register];
    try exact I.
  intro Hcfg. subst.
  discriminate He.
Qed.

Local Lemma xret_guarded_sail_misa_u_enabled_run s :
  bv_bit (ST.register_lookup sail_misa_reg s) 20 = true ->
  exists tr, sail_run (xret_register_effects) (Sail.currentlyEnabled ST.Ext_U)
    s true s tr.
Proof.
  intro Hu. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_U ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 20 20) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 20 20) ('b"1") = bv_bit w 20%N)
    by (intro w; mword1_bit_eq_vec 20%N).
  rewrite Hbit. unfold sail_misa_reg in Hu. rewrite Hu. constructor.
Qed.

Local Lemma xret_guarded_sail_zca_disabled_run s :
  bv_bit (ST.register_lookup sail_misa_reg s) 2 = false ->
  exists tr, sail_run (xret_register_effects) (Sail.currentlyEnabled ST.Ext_Zca)
    s false s tr.
Proof.
  intro Hc. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_C ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 2 2) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 2 2) ('b"1") = bv_bit w 2%N)
    by (intro w; mword1_bit_eq_vec 2%N).
  rewrite Hbit. unfold sail_misa_reg in Hc. rewrite Hc. constructor.
Qed.

Local Lemma xret_guarded_sail_zca_check_runs s :
  sail_misa_c_enabled s ->
  exists tr, sail_run (xret_register_effects) (Sail.currentlyEnabled ST.Ext_Zca)
    s true s tr.
Proof.
  intro Hc.
  eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |].
  cbn beta iota zeta.
  unfold sail_misa_c_enabled, sail_misa_reg in Hc.
  rewrite Hc. constructor.
Qed.

Local Lemma xret_guarded_read_mstatus_runs s :
  exists tr v, sail_run (xret_register_effects)
    (Sail.read_mstatus tt) s v s tr.
Proof.
  unfold Sail.read_mstatus.
  assert (Hssd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  rewrite Hssd.
  eexists. eexists.
  econstructor; [reflexivity |].
  cbn beta iota zeta.
  constructor.
Qed.

Local Lemma xret_guarded_align_pc_noop_runs s (epc : mword 64) :
  epc_aligned (ST.register_lookup sail_misa_reg s) epc ->
  exists tr, sail_run (xret_register_effects)
    (Sail.align_pc epc) s epc s tr.
Proof.
  intros [H0 H1].
  unfold Sail.align_pc.
  destruct (bv_bit (ST.register_lookup sail_misa_reg s) 2) eqn:Hc.
  - assert (Hmc : sail_misa_c_enabled s).
    { unfold sail_misa_c_enabled.
      change (Sail._get_Misa_C ?w) with (subrange_vec_dec w 2 2).
      assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 2 2) ('b"1") = bv_bit w 2%N)
        by (intro w; mword1_bit_eq_vec 2%N).
      apply eq_vec_true_iff. rewrite Hbit. exact Hc. }
    destruct (xret_guarded_sail_zca_check_runs s Hmc) as [tr Htr].
    eexists. eapply sail_run_bind; [exact Htr |].
    cbn beta iota zeta.
    replace (update_vec_dec epc 0 ('b"0")) with epc.
    + constructor.
    + unfold update_vec_dec, update_mword_dec.
      symmetry.
      transitivity (bv_set_field epc 0%N (Z_to_bv 1 0)).
      * apply (update_slice_eq_bv_set_field epc 0%N 1%N ('b"0")). lia.
      * transitivity (bv_set_bit epc 0%N false).
        -- symmetry. apply (bv_set_bit_eq_bv_set_field epc 0%N false). lia.
        -- apply bv_set_bit_noop; [lia | exact H0].
  - assert (H1' : bv_bit epc 1 = false).
    { apply H1. exact Hc. }
    destruct (xret_guarded_sail_zca_disabled_run s Hc) as [tr Htr].
    eexists. eapply sail_run_bind; [exact Htr |].
    cbn beta iota zeta.
    replace (zeros' (1 - (0 - 1))) with (Z_to_bv 2 0)
      by (apply bv_eq; reflexivity).
    replace (update_subrange_vec_dec epc 1 0 (Z_to_bv 2 0)) with epc.
    + constructor.
    + unfold update_subrange_vec_dec.
      rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      symmetry. transitivity (bv_set_field epc 0%N (Z_to_bv 2 0)).
      * apply (update_slice_eq_bv_set_field epc 0%N 2%N (Z_to_bv 2 0)). lia.
      * apply bv_set_field_noop_zero2; assumption.
Qed.

Local Lemma xret_guarded_execute_mret s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  let ms := ST.register_lookup mstatus_reg s in
  let mpp :=
    match priv_of_bv (bv_extract 11 2 ms) with
    | Some p => p | None => PrivU end in
  exists tr s',
    sail_run (xret_register_effects) (Sail.execute (ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' tr.
Proof.
  intros Hpriv Hmpp Hmpv Hu Hal ms mpp.
  change (Sail.execute (ST.MRET tt)) with (Sail.execute_MRET tt).
  unfold Sail.execute_MRET.
  set (ms1 := bv_set_bit ms mstatus_MIE_bit (bv_bit ms mstatus_MPIE_bit)).
  set (ms2 := bv_set_bit ms1 mstatus_MPIE_bit true).
  set (ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv PrivU)).
  set (s1 := ST.register_set mstatus_reg ms1 s).
  set (s2 := ST.register_set mstatus_reg ms2 s1).
  assert (Hmpp_eq : Sail._get_Mstatus_MPP ms2 = bv_extract 11 2 ms).
  { unfold Sail._get_Mstatus_MPP, subrange_vec_dec.
    rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    transitivity (bv_extract 11 2 ms2); [reflexivity |].
    unfold ms2, ms1.
    rewrite !bv_extract_11_2_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit; lia).
    reflexivity. }
  assert (Hmpv_eq : bv_bit ms2 39 = false).
  { unfold ms2, ms1.
    rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit; lia).
    cbn [N.eqb]. exact Hmpv. }
   assert (Hmpv_0 : Sail._get_Mstatus_MPV ms2 = ('b"0")).
   { assert (Hbit : eq_vec (Sail._get_Mstatus_MPV ms2) ('b"1") = false).
     { change (Sail._get_Mstatus_MPV ms2) with (subrange_vec_dec ms2 39 39).
       transitivity (bv_bit ms2 39%N); [mword1_bit_eq_vec 39%N | exact Hmpv_eq]. }
     apply eq_vec_false_iff in Hbit.
     apply bv_eq.
     pose proof (bv_unsigned_in_range 1 (Sail._get_Mstatus_MPV ms2)) as Hr.
     change (0 <= bv_unsigned (Sail._get_Mstatus_MPV ms2) < 2) in Hr.
     destruct (Z.eq_dec (bv_unsigned (Sail._get_Mstatus_MPV ms2)) 1) as [Hone|Hzero].
     - exfalso. apply Hbit. apply bv_eq. exact Hone.
     - change (bv_unsigned ('b"0")) with 0. lia. }
   assert (Hmpv_read : exists trp,
     sail_run (xret_register_effects)
       (if eq_vec (Sail._get_Mstatus_MPP ms2) ('b"11")
         then ST.returnM ('b"0")
         else ST.Defs.read_reg mstatus_reg >>= fun w6 =>
              ST.returnM (Sail._get_Mstatus_MPV w6))
       s2 ('b"0") s2 trp).
   { destruct (@eq_vec 2 (Sail._get_Mstatus_MPP ms2) ('b"11")).
     - eexists. constructor.
     - eexists. econstructor; [reflexivity |].
       unfold s2. rewrite register_lookup_set_same, Hmpv_0. constructor. }
   assert (Hpriv_pure : Sail.privLevel_bits_forwards (Sail._get_Mstatus_MPP ms2, ('b"0")) =
     ST.returnM (sail_privilege_of mpp)).
   { rewrite Hmpp_eq.
       pose proof (bv_unsigned_in_range 2 (bv_extract 11 2 ms)) as Hr.
      change (0 <= bv_unsigned (bv_extract 11 2 ms) < 4) in Hr.
      assert (Hval : bv_extract 11 2 ms = Z_to_bv 2 0 \/
                     bv_extract 11 2 ms = Z_to_bv 2 1 \/
                     bv_extract 11 2 ms = Z_to_bv 2 2 \/
                     bv_extract 11 2 ms = Z_to_bv 2 3).
      { destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 0);
        [left; apply bv_eq; exact e|].
        destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 1);
        [right; left; apply bv_eq; exact e|].
        destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 2);
        [right; right; left; apply bv_eq; exact e|].
        right; right; right; apply bv_eq; change (bv_unsigned (Z_to_bv 2 3)) with 3; lia. }
       destruct Hval as [Hv | [Hv | [Hv | Hv]]];
         unfold mpp; rewrite Hv in *; try contradiction; reflexivity. }
   destruct Hmpv_read as [trp Htrp].
  set (s3 := ST.register_set sail_priv_reg (sail_privilege_of mpp) s2).
  set (s4 := ST.register_set mstatus_reg ms3 s3).
  set (s5 := ST.register_set mstatus_reg ms3 s4).
  assert (Hu_s3 : bv_bit (ST.register_lookup sail_misa_reg s3) 20 = true).
  { unfold s3, s2, s1.
    rewrite !register_lookup_set_other by reflexivity. exact Hu. }
  destruct (xret_guarded_sail_misa_u_enabled_run s3 Hu_s3) as [tru Htru].
  set (s6 := if negb (bool_decide (mpp = PrivM))
             then ST.register_set mstatus_reg (bv_set_bit ms3 mstatus_MPRV_bit false) s5
             else s5).
   assert (Hmprv_sub : exists trm,
     sail_run (xret_register_effects)
       (if negb (bool_decide (mpp = PrivM)) then
          ST.Defs.read_reg mstatus_reg >>= fun w15 =>
          ST.Defs.write_reg mstatus_reg (update_subrange_vec_dec w15 17 17 ('b"0"))
        else ST.returnM tt)
       s5 tt s6 trm).
   { unfold s6.
     destruct (negb (bool_decide (mpp = PrivM))); [|eexists; constructor].
     assert (Hmprv_eq : update_subrange_vec_dec ms3 17 17 ('b"0") =
                        bv_set_bit ms3 mstatus_MPRV_bit false).
     { unfold update_subrange_vec_dec. rewrite autocast_refl.
       unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
       apply (update_slice_1_eq_bv_set_bit ms3 mstatus_MPRV_bit ('b"0")).
       unfold mstatus_MPRV_bit; lia. }
     eexists. econstructor; [reflexivity |].
     unfold s5 at 1. rewrite register_lookup_set_same, Hmprv_eq.
     econstructor; [reflexivity | constructor]. }
  destruct Hmprv_sub as [trm Htrm].
   destruct (xret_guarded_read_mstatus_runs s6) as [tr_rm [v_rm Hrm]].
  assert (Hal_s6 : epc_aligned (ST.register_lookup sail_misa_reg s6) (ST.register_lookup mepc_reg s6)).
  { unfold s6, s5, s4, s3, s2, s1.
    destruct (negb (bool_decide (mpp = PrivM)));
      rewrite !register_lookup_set_other by reflexivity; exact Hal. }
  destruct (xret_guarded_align_pc_noop_runs s6 (ST.register_lookup mepc_reg s6) Hal_s6) as [tra Htra].
  set (s_final := put_sail_nextpc s6 (ST.register_lookup mepc_reg s6)).
  eexists. exists s_final.
  unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
    econstructor; [reflexivity |]. rewrite Hpriv.
    cbn [Instances.generic_neq Instances.generic_eq decide_rel bool_decide negb].
    change (Sail.ext_check_xret_priv ST.Machine) with true. cbn iota.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    fold mstatus_reg. fold ms.
    assert (H1 : update_subrange_vec_dec ms 3 3 (Sail._get_Mstatus_MPIE ms) = ms1).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms mstatus_MIE_bit (eq_vec (Sail._get_Mstatus_MPIE ms) ('b"1"))).
      - apply (update_slice_1_eq_bv_set_bit ms mstatus_MIE_bit (Sail._get_Mstatus_MPIE ms)).
        unfold mstatus_MIE_bit; lia.
      - unfold ms1. f_equal.
        change (Sail._get_Mstatus_MPIE ms) with (subrange_vec_dec ms 7 7).
        mword1_bit_eq_vec 7%N. }
    rewrite H1.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    unfold s1 in *. rewrite register_lookup_set_same.
    assert (H2 : update_subrange_vec_dec ms1 7 7 ('b"1") = ms2).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms1 mstatus_MPIE_bit ('b"1")).
      unfold mstatus_MPIE_bit; lia. }
    rewrite H2.
    econstructor; [reflexivity |].
    fold s1. fold s2.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    assert (Hlookup2 : ST.register_lookup mstatus_reg s2 = ms2)
      by (unfold s2; apply register_lookup_set_same).
    rewrite ?Hlookup2, ?register_lookup_set_same.
    fold s2.
    fold (@ST.Defs.bind (mword 1) ST.ExecutionResult).
    eapply sail_run_bind; [exact Htrp |].
    cbn beta. rewrite Hpriv_pure.
    econstructor; [reflexivity |].
    fold s3.
    econstructor; [reflexivity |].
    eapply sail_run_bind; [exact Htru |].
    cbn beta iota zeta.
    unfold s3 at 1, s2, s1.
    rewrite register_lookup_set_other by reflexivity.
    rewrite !register_lookup_set_same.
    assert (H3 : update_subrange_vec_dec ms2 12 11 (Sail.privLevel_to_bits ST.User) = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_eq_bv_set_field ms2 mstatus_MPP_lo 2%N (Sail.privLevel_to_bits ST.User)).
      unfold mstatus_MPP_lo; lia. }
    rewrite H3.
    econstructor; [reflexivity |].
    fold s4.
    econstructor; [reflexivity |].
    unfold s4. rewrite register_lookup_set_same.
    assert (Hmpv3 : update_subrange_vec_dec ms3 39 39 ('b"0") = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms3 39%N false).
      - apply (update_slice_1_eq_bv_set_bit ms3 39%N ('b"0")). lia.
      - apply bv_set_bit_noop; [lia |].
        unfold ms3.
        rewrite bv_bit_bv_set_field by (unfold mstatus_MPP_lo; lia).
        cbn. exact Hmpv_eq. }
    rewrite Hmpv3.
    econstructor; [reflexivity |].
    fold s5.
    econstructor; [reflexivity |].
    assert (Hpriv_s5 : ST.register_lookup sail_priv_reg s5 = sail_privilege_of mpp).
    { unfold s5, s4, s3. rewrite !register_lookup_set_other by reflexivity.
      apply register_lookup_set_same. }
    first [rewrite Hpriv_s5 |
      unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv_s5;
      unfold s5, s4, s3, s2, s1 in Hpriv_s5;
      rewrite Hpriv_s5].
    assert (HnotM : Instances.generic_neq (sail_privilege_of mpp) ST.Machine =
      negb (bool_decide (mpp = PrivM))) by (destruct mpp; reflexivity).
    rewrite HnotM.
    change Sail.xret_clears_mstatus_mprv with true.
    destruct (negb (bool_decide (mpp = PrivM))) eqn:Hclear in Htrm |- *;
      cbn [ST.returnM ST.Defs.returnm ST.Interface.iMon_bind].
    all: first
      [ lazymatch type of Htrm with
        | sail_run _ ?prefix _ _ _ _ => eapply sail_run_bind with (m := prefix); [exact Htrm |]
        end
      | lazymatch goal with
        | |- sail_run _ ?program _ _ _ _ =>
          eapply (sail_run_bind _ _ (fun _ : unit => program) _ _ _ _ _ _ _ Htrm)
        end ].
    all: econstructor; [reflexivity |].
    all: assert (Hpriv_s6 : ST.register_lookup sail_priv_reg s6 = sail_privilege_of mpp)
      by (unfold s6, s5, s4, s3; rewrite Hclear;
          rewrite !register_lookup_set_other by reflexivity; apply register_lookup_set_same).
    all: unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv_s6.
    all: rewrite Hpriv_s6.
    all: rewrite Hpriv;
      change (Sail.xret_clear_dbltrp ST.Machine (sail_privilege_of mpp)) with (ST.returnM tt).
    all: change (Sail.hartSupports ST.Ext_Zicfilp) with (ST.returnM false); cbn iota.
    all: change (Sail.hartSupports ST.Ext_Sdtrig) with (ST.returnM false); cbn iota.
    all: assert (Hcsr1 : Sail.csr_name_map_backwards "mstatus" = ST.returnM (Z_to_bv 12 0x300))
      by (vm_compute; reflexivity).
    all: assert (Hcsr2 : Sail.csr_name_map_backwards "mstatush" = ST.returnM (Z_to_bv 12 0x310))
      by (vm_compute; reflexivity).
    all: rewrite Hcsr1, Hcsr2;
      cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
    all: eapply sail_run_bind with (m := Sail.read_mstatus tt); [exact Hrm |].
    all: cbn beta iota zeta; econstructor; [reflexivity |].
    all: rewrite Hpriv_s6;
      change (Sail.xret_modifies_vsstatus ST.Machine (sail_privilege_of mpp)) with (ST.returnM false).
    all: cbn beta iota zeta;
      change (Sail.get_config_print_exception tt) with false;
      change Sail.plat_reservation_invalidate_on_xret with false; cbn iota.
    all: change (Sail.prepare_xret_target ST.Machine) with (Sail.get_xepc ST.Machine);
      unfold Sail.get_xepc; econstructor; [reflexivity |].
    all: fold mepc_reg; eapply sail_run_bind; [exact Htra |].
    all: unfold Sail.set_next_pc; econstructor; [reflexivity | constructor].
Qed.


Lemma sail_execute_mret_slot16_safe s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hpriv Hmpp Hmpv Hu Halign.
  destruct (xret_guarded_execute_mret s Hpriv Hmpp Hmpv Hu Halign)
    as (tr & s' & Hrun).
  exists tr, s'. split.
  - now apply xret_guarded_run_forgets.
  - exact (xret_guarded_run_slot16_safe _ s Sail.RETIRE_SUCCESS s' tr Hrun).
Qed.
