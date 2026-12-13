(** * Slot 16 event safety for ordinary RV64 Bare address translation *)
From Stdlib Require Import List Bool.
From Riscv Require Import sail_riscv_types sail_riscv.
From SailStdpp Require Import Values Instances.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PmpEquiv ScalarAccessPaging SailBareTranslate SailScalarPhysicalBus
  Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivPteRead ScalarAccessPmaRangeComposition
  ScalarAccessPmpSlot16Trace ScalarAccessBareSatpSlot16Trace.
Import ListNotations.

Local Lemma scalar_bare_senvcfg_slot16_safe s :
  exists v tr, sail_run (with_registers reject_effects) (Sail.read_senvcfg tt) s v s tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    eqn:Hvirtual.
  all: eexists; eexists; split; [|shelve].
  all: do 4 (eapply SailRunNext; [reflexivity|]);
    rewrite Hvirtual; cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  - econstructor; [reflexivity|constructor].
  - constructor.
  Unshelve. all: repeat constructor.
Qed.

Theorem sail_scalar_translate_bare_slot16_safe_run board cs eff va access s mem :
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  Sail.is_shadow_stack_access access = ST.returnM false ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hprofile Hbare Hshadow.
  destruct (sail_scalar_bare_satp_mode_slot16_safe_run reject_effects cs eff s Hprofile Hbare)
    as (t_mode & Hmode & Hsafe_mode).
  set (priv := pmp_sail_priv eff) in *.
  assert (Hvuser : Instances.generic_eq priv ST.VirtualUser = false)
    by (destruct eff; reflexivity).
  assert (Hvsup : Instances.generic_eq priv ST.VirtualSupervisor = false)
    by (destruct eff; reflexivity).
  assert (Hukte : exists tr, sail_run (with_registers reject_effects)
      (Sail.is_svukte_qualified access priv ST.Bare) s false s tr /\
      Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.is_svukte_qualified. rewrite Hvuser.
    change (ST.Defs.and_boolM (ST.returnM false) _) with (ST.returnM false).
    rewrite SailBareTranslate.bind_return. cbn beta iota.
    destruct (scalar_bare_senvcfg_slot16_safe s) as (v & t_read & Hread & Hsafe_read).
    eexists. split.
    - eapply sail_run_bind; [eapply sail_run_bind; [exact Hread|constructor]|].
      change (Instances.generic_neq ST.Bare ST.Bare) with false. constructor.
    - rewrite !app_nil_r. exact Hsafe_read. }
  destruct Hukte as (t_ukte & Hukte & Hsafe_ukte).
  assert (Hstage : sail_run (with_registers reject_effects)
      (Sail.translate_vs_stage (ST.Virtaddr va) access priv) s
      (Values.Ok (va, ST.PBMT_PMA, tt)) s ((t_mode ++ []) ++ [])).
  { unfold Sail.translate_vs_stage. rewrite Hvsup, Hvuser. cbn [orb].
    eapply sail_run_bind; [eapply sail_run_bind; [exact Hmode|constructor]|].
    change (Instances.generic_eq ST.Bare ST.Bare) with true.
    cbn beta iota. cbn [Sail.bits_of_virtaddr]. rewrite zero_extend_64_id. constructor. }
  assert (Hrun : exists tr, sail_run (with_registers reject_effects)
      (Sail.translateAddr (ST.Virtaddr va) access priv) s
      (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold Sail.translateAddr. cbn beta zeta. rewrite Hvsup, Hvuser. cbn [orb].
    eexists. split; [|shelve]. eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
    cbn beta. rewrite Hshadow, mr_lift_return, mr_bind_return.
    cbn beta iota zeta. rewrite mr_seq_return.
    unfold ST.Defs.and_boolM at 1.
    eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
    cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
    eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
    constructor.
    Unshelve. repeat rewrite app_nil_r.
    repeat first [exact Hsafe_mode | exact Hsafe_ukte | apply Forall_app; split | constructor]. }
  destruct Hrun as (tr & Hrun & Hsafe). exists tr. split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun).
  - exact Hsafe.
Qed.
