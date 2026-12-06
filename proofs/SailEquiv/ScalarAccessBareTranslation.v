(** * Matched Bare translation at every ordinary effective privilege *)
From Stdlib Require Import List Bool.
From stdpp Require Import decidable.
From Riscv Require Import sail_riscv_types sail_riscv.
From SailStdpp Require Import Values Instances.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PmpEquiv ScalarAccessPaging SailBareTranslate SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivPteRead ScalarAccessPmaRangeComposition.

Import ListNotations.

Local Lemma scalar_bare_senvcfg_read s :
  exists v tr, sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr.
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    eqn:Hvirtual; eexists; eexists;
    do 4 (eapply SailRunNext; [reflexivity|]);
    rewrite Hvirtual; cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  - econstructor; [reflexivity|constructor].
  - constructor.
Qed.

Local Lemma scalar_register_only_ptw_trace_empty base size {A} (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  Sv39EquivWalkRun.ptw_read_txns base size tr = [].
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH].
  - reflexivity.
  - destruct oc; cbn [with_registers reject_effects] in Hhandle; try discriminate;
      exact IH.
Qed.

Theorem sail_scalar_translate_bare_with_trace cfg cs eff va access s mem base size :
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  Sail.is_shadow_stack_access access = ST.returnM false ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Sv39EquivWalkRun.ptw_read_txns base size tr = [].
Proof.
  intros Hprofile Hbare Hshadow.
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hprofile) as [t_mode Hmode].
  rewrite Hbare in Hmode.
  set (priv := pmp_sail_priv eff) in *.
  assert (Hvuser : Instances.generic_eq priv ST.VirtualUser = false)
    by (destruct eff; reflexivity).
  assert (Hvsup : Instances.generic_eq priv ST.VirtualSupervisor = false)
    by (destruct eff; reflexivity).
  assert (Hukte : exists tr, sail_run (with_registers reject_effects)
      (Sail.is_svukte_qualified access priv ST.Bare) s false s tr).
  { unfold Sail.is_svukte_qualified. rewrite Hvuser.
    change (ST.Defs.and_boolM (ST.returnM false) _) with (ST.returnM false).
    rewrite SailBareTranslate.bind_return. cbn beta iota.
    destruct (scalar_bare_senvcfg_read s) as (v & t_read & Hread).
    eexists. eapply sail_run_bind; [eapply sail_run_bind; [exact Hread|constructor]|].
    change (Instances.generic_neq ST.Bare ST.Bare) with false. constructor. }
  destruct Hukte as [t_ukte Hukte].
  assert (Hstage : sail_run (with_registers reject_effects)
      (Sail.translate_vs_stage (ST.Virtaddr va) access priv) s
      (Values.Ok (va, ST.PBMT_PMA, tt)) s ((t_mode ++ []) ++ [])).
  { unfold Sail.translate_vs_stage. rewrite Hvsup, Hvuser. cbn [orb].
    eapply sail_run_bind; [eapply sail_run_bind; [exact Hmode|constructor]|].
    change (Instances.generic_eq ST.Bare ST.Bare) with true.
    cbn beta iota. cbn [Sail.bits_of_virtaddr]. rewrite zero_extend_64_id. constructor. }
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
      (Sail.translateAddr (ST.Virtaddr va) access priv) s
      (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) s tr).
  { unfold Sail.translateAddr. cbn beta zeta. rewrite Hvsup, Hvuser. cbn [orb].
    eexists. eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
    cbn beta. rewrite Hshadow, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. rewrite mr_seq_return.
    unfold ST.Defs.and_boolM at 1.
    eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
    cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
    eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
    constructor. }
  destruct Hrun as [tr Hrun]. exists tr. split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    cfg mem _ _ _ _ _ _ Hrun).
  - exact (scalar_register_only_ptw_trace_empty base size _ _ _ _ _ Hrun).
Qed.

Theorem sail_scalar_translate_bare cfg cs eff va access s mem :
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  Sail.is_shadow_stack_access access = ST.returnM false ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr.
Proof.
  intros Hprofile Hbare Hshadow.
  destruct (sail_scalar_translate_bare_with_trace cfg cs eff va access s mem
    (vb_ram_base cfg) (vb_ram_size cfg) Hprofile Hbare Hshadow) as (tr & Hrun & _).
  now exists tr.
Qed.

Theorem scalar_bare_direct_translation_agrees bcfg cfg cs tlb priv access va s mem :
  let eff := effective_priv cs priv access in
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  sv39_permission_access access (pmp_sail_access access) ->
  translate_addr_direct cfg cs tlb priv access va [] (TransOk va tlb) /\
  translate_addr cfg cs tlb priv access va [] (TransOk va tlb) /\
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access access) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr.
Proof.
  intros eff Hprofile Hbare Haccess. split; [now apply TransDirect_Bare|].
  split; [now apply Trans_Bare|].
  apply (sail_scalar_translate_bare bcfg cs eff va _ s mem Hprofile Hbare).
  destruct Haccess; reflexivity.
Qed.
