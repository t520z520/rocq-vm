(** * Scalar-board interrupt dispatch agrees with source selection and delegation *)
From Stdlib Require Import ZArith NArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge
  SailIrqUpdate MachineRegisterEquiv HartStateEquiv SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition PrivEquiv_MretSret
  IrqEquivSelect IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivMipWord
  IrqEquivPendingMask IrqEquivGetPendingSet IrqEquivLatchValues IrqEquivPriorityDispatch.

Open Scope Z_scope.

Theorem sail_scalar_dispatch_interrupt_mie_zero cfg h s mem :
  R_hart h s ->
  csr_mie (hart_csr h) = sail_zero64 ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg s))
    (s, mem) None (s, mem) tr.
Proof.
  intros Hrel Hzero.
  pose proof (R_mc_mie _ _ (R_hart_machine_csrs h s Hrel)) as Hmie.
  change (ST.register_lookup r_mie s = csr_mie (hart_csr h)) in Hmie.
  rewrite Hzero in Hmie.
  destruct (dispatchInterrupt_zero_runs reject_effects
    (ST.register_lookup ClockBridge.sail_priv_reg s) s Hmie) as [tr Hrun].
  exists tr.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_source_select_mie_zero cs priv irqs mtime :
  csr_mie cs = sail_zero64 -> select_pending_interrupt cs priv irqs mtime = None.
Proof.
  intro Hmie.
  assert (Hzero_r : forall x : word64, bv_and x sail_zero64 = sail_zero64).
  { intros x. apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land (bv_unsigned x) 0 = 0). apply Z.land_0_r. }
  assert (Hzero_l : forall x : word64, bv_and sail_zero64 x = sail_zero64).
  { intros x. apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land 0 (bv_unsigned x) = 0). apply Z.land_0_l. }
  unfold select_pending_interrupt, pending_interrupts.
  rewrite Hmie, Hzero_r, !Hzero_l.
  destruct priv; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    reflexivity.
Qed.

(** The source selector and the Sail dispatch use the post-update state.
    The boundary relates the raw mip and platform signals at that point. *)
Theorem sail_scalar_dispatch_interrupt_agrees cfg h s mem irqs mtime :
  let cs := hart_csr h in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg s))
    (s, mem)
    (option_map (fun irq => (sail_interrupt_of irq, sail_target_of_source_irq cs (hart_priv h) irq))
      (select_pending_interrupt cs (hart_priv h) irqs mtime))
    (s, mem) tr.
Proof.
  intros cs Hrel HS Hmip Hmask.
  destruct (@eq_vec 64 (csr_mie cs) sail_zero64) eqn:Hnonzero.
  { apply (proj1 (@eq_vec_true_iff 64 (csr_mie cs) sail_zero64)) in Hnonzero.
    rewrite (scalar_source_select_mie_zero cs (hart_priv h) irqs mtime Hnonzero).
    exact (sail_scalar_dispatch_interrupt_mie_zero cfg h s mem Hrel Hnonzero). }
  destruct (R_hart_machine_csrs h s Hrel)
    as [Hmisa Hstatus Hmie Hdeleg Hedeleg Htvec Hepc Hcause Htval].
  change (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs) in Hstatus.
  pose proof (R_hart_privilege h s Hrel) as Hpriv.
  change (ST.register_lookup ClockBridge.sail_priv_reg s =
    irq_mode_in_sail (hart_priv h)) in Hpriv.
  assert (HmIE : generated_mie_at s (hart_priv h) =
    match hart_priv h with
    | PrivM => bv_bit (csr_mstatus cs) mstatus_MIE_bit
    | PrivS | PrivU => true
    end).
  { destruct (hart_priv h); try reflexivity.
    change (eq_vec (Sail._get_Mstatus_MIE
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1") =
      bv_bit (csr_mstatus cs) 3%N).
    rewrite Hstatus. unfold Sail._get_Mstatus_MIE.
    mword1_bit_eq_vec 3%N. }
  assert (HsIE : generated_sie_at s (hart_priv h) =
    match hart_priv h with
    | PrivM => false
    | PrivS => bv_bit (csr_mstatus cs) mstatus_SIE_bit
    | PrivU => true
    end).
  { destruct (hart_priv h); try reflexivity.
    change (eq_vec (Sail._get_Mstatus_SIE
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) ('b"1") =
      bv_bit (csr_mstatus cs) 1%N).
    rewrite Hstatus. unfold Sail._get_Mstatus_SIE.
    mword1_bit_eq_vec 1%N. }
  set (pm := bv_and (pending_interrupts cs irqs mtime) (bv_not (csr_mideleg cs))).
  set (ps := bv_and (pending_interrupts cs irqs mtime) (csr_mideleg cs)).
  destruct (interrupt_priority_groups_supported cs irqs mtime) as [Hpm Hps].
  assert (Hpending : exists tr, sail_run (with_registers reject_effects)
    (Sail.getPendingSet (irq_mode_in_sail (hart_priv h))) s
    (irq_get_pending_result (generated_mie_at s (hart_priv h))
      (generated_sie_at s (hart_priv h)) pm ps) s tr).
  { apply (sail_msu_pending_with_actual_latches reject_effects s (hart_priv h)
      (csr_mie cs) (csr_mideleg cs) (get_mip cs irqs mtime) pm ps).
    - eapply Ext_S_true_runs; [reflexivity | exact HS].
    - apply Ext_H_false_runs.
    - now apply sail_read_mip_word_agrees.
    - exact Hmie.
    - exact Hnonzero.
    - exact Hdeleg.
    - reflexivity.
    - reflexivity. }
  destruct Hpending as [t Hpending].
  destruct (dispatchInterrupt_matches_select_pending_interrupt reject_effects s
    (irq_mode_in_sail (hart_priv h)) (hart_priv h) cs irqs mtime
    (generated_mie_at s (hart_priv h)) (generated_sie_at s (hart_priv h)) pm ps t
    Hpm Hps eq_refl HmIE HsIE eq_refl eq_refl Hpending) as [tr [Hdispatch Hresult]].
  unfold pm, ps in Hdispatch.
  rewrite HmIE, HsIE, (handwritten_priority_matches_interrupt_and_target cs (hart_priv h) irqs mtime) in Hdispatch.
  exists tr. rewrite Hpriv.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

(** The source selector and the Sail dispatch use the post-update state.
    The boundary relates the raw mip and platform signals at that point. *)
Theorem sail_scalar_dispatch_interrupt_none cfg h s mem irqs mtime :
  let cs := hart_csr h in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg s))
    (s, mem) None (s, mem) tr.
Proof.
  intros cs Hrel HS Hmip Hmask Hselected.
  destruct (sail_scalar_dispatch_interrupt_agrees cfg h s mem irqs mtime Hrel HS Hmip Hmask)
    as (tr & Hdispatch).
  unfold cs in Hselected. rewrite Hselected in Hdispatch. now exists tr.
Qed.
