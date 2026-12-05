From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailIrqUpdate IrqEquivSelect
  IrqEquivGetPendingSet.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Definition dispatch_get_pending_result
    (r : option (mword 64 * ST.Privilege)) :
    option (ST.InterruptType * ST.Privilege) :=
  match r with
  | None => None
  | Some (ip, priv) =>
      option_map (fun intr => (intr, priv)) (Sail.findPendingInterrupt ip)
  end.

Definition handwritten_priority_groups
    (mIE sIE : bool) (pm ps : word64) :
    option (ST.InterruptType * ST.Privilege) :=
  match (if mIE then pick_highest_irq pm else None) with
  | Some i => Some (IrqEquivSelect.sail_interrupt_of i, ST.Machine)
  | None =>
      if sIE then option_map
        (fun i => (IrqEquivSelect.sail_interrupt_of i, ST.Supervisor))
        (pick_highest_irq ps)
      else None
  end.

Definition sail_privilege_of_mode (p : PrivilegeMode) : ST.Privilege :=
  match p with
  | PrivM => ST.Machine
  | PrivS => ST.Supervisor
  | PrivU => ST.User
  end.

Lemma dispatchInterrupt_from_getPendingSet fallback s priv r tr :
  sail_run (with_registers fallback) (Sail.getPendingSet priv) s r s tr ->
  exists tr', sail_run (with_registers fallback) (Sail.dispatchInterrupt priv)
    s (dispatch_get_pending_result r) s tr'.
Proof.
  intro Hset.
  unfold Sail.dispatchInterrupt.
  eapply bind_exists with (v := r) (s1 := s).
  - exists tr. exact Hset.
  - destruct r as [[ip p] |]; cbn [dispatch_get_pending_result].
    + apply return_runs.
    + apply return_runs.
Qed.

(** This is the exact join between the real generated getPendingSet result
    and dispatchInterrupt's pure findPendingInterrupt decode. Under six-bit
    masks, priority_groups_agree turns that result into the same M-before-S
    priority expression as the handwritten selector. *)
Lemma dispatch_get_pending_agrees_with_priority mIE sIE (pm ps : word64)
    (Hpm : IrqEquivSelect.six_irq_mask pm)
    (Hps : IrqEquivSelect.six_irq_mask ps) :
  dispatch_get_pending_result
    (IrqEquivGetPendingSet.irq_get_pending_result mIE sIE pm ps) =
  handwritten_priority_groups mIE sIE pm ps.
Proof.
  unfold dispatch_get_pending_result, handwritten_priority_groups,
    IrqEquivGetPendingSet.irq_get_pending_result, sail_zero64.
  pose proof (IrqEquivSelect.priority_groups_agree pm ps mIE sIE Hpm Hps) as H.
  destruct (mIE && @neq_vec 64 pm (Z_to_bv 64 0)) eqn:Hm;
  destruct (sIE && @neq_vec 64 ps (Z_to_bv 64 0)) eqn:Hs;
    rewrite ?Hm, ?Hs in *; exact H.
Qed.

Lemma pick_highest_irq_zero : pick_highest_irq (Z_to_bv 64 0) = None.
Proof. vm_compute. reflexivity. Qed.

(** This is the source-selector seam. Hpm/Hps state the exact word
    correspondence needed after relating Sail and handwritten bitvectors;
    HmIE/HsIE state the privilege-specific enable equations. *)
Lemma handwritten_priority_projects_to_select cs hpriv irqs mtime
    mIE sIE (pm ps : word64)
    (HmIE : mIE =
      match hpriv with
      | PrivM => bv_bit (csr_mstatus cs) mstatus_MIE_bit
      | PrivS | PrivU => true
      end)
    (HsIE : sIE =
      match hpriv with
      | PrivM => false
      | PrivS => bv_bit (csr_mstatus cs) mstatus_SIE_bit
      | PrivU => true
      end)
    (Hpm : pm = bv_and (pending_interrupts cs irqs mtime)
      (bv_not (csr_mideleg cs)))
    (Hps : ps = bv_and (pending_interrupts cs irqs mtime)
      (csr_mideleg cs)) :
  option_map fst (handwritten_priority_groups mIE sIE pm ps) =
  option_map IrqEquivSelect.sail_interrupt_of
    (select_pending_interrupt cs hpriv irqs mtime).
Proof.
  unfold handwritten_priority_groups, select_pending_interrupt.
  rewrite HmIE, HsIE, Hpm, Hps.
  destruct hpriv; cbn beta iota zeta;
  destruct (bv_bit (csr_mstatus cs) mstatus_MIE_bit),
    (bv_bit (csr_mstatus cs) mstatus_SIE_bit);
  cbn beta iota zeta;
  rewrite ?pick_highest_irq_zero;
  destruct (pick_highest_irq
    (bv_and (pending_interrupts cs irqs mtime) (bv_not (csr_mideleg cs))));
  destruct (pick_highest_irq
    (bv_and (pending_interrupts cs irqs mtime) (csr_mideleg cs)));
    reflexivity.
Qed.

Theorem dispatchInterrupt_getPendingSet_six_irq_priority fallback s priv
    mIE sIE (pm ps : word64) trSet :
  IrqEquivSelect.six_irq_mask pm ->
  IrqEquivSelect.six_irq_mask ps ->
  sail_run (with_registers fallback) (Sail.getPendingSet priv) s
    (IrqEquivGetPendingSet.irq_get_pending_result mIE sIE pm ps) s trSet ->
  exists tr, sail_run (with_registers fallback) (Sail.dispatchInterrupt priv)
    s (handwritten_priority_groups mIE sIE pm ps) s tr.
Proof.
  intros Hpm Hps Hset.
  destruct (dispatchInterrupt_from_getPendingSet fallback s priv
    (IrqEquivGetPendingSet.irq_get_pending_result mIE sIE pm ps) trSet Hset)
    as [tr Hdispatch].
  rewrite (dispatch_get_pending_agrees_with_priority mIE sIE pm ps Hpm Hps)
    in Hdispatch.
  eauto.
Qed.

Theorem dispatchInterrupt_matches_select_pending_interrupt
    fallback s priv hpriv cs irqs mtime mIE sIE (pm ps : word64) trSet :
  IrqEquivSelect.six_irq_mask pm ->
  IrqEquivSelect.six_irq_mask ps ->
  priv = sail_privilege_of_mode hpriv ->
  mIE =
    match hpriv with
    | PrivM => bv_bit (csr_mstatus cs) mstatus_MIE_bit
    | PrivS | PrivU => true
    end ->
  sIE =
    match hpriv with
    | PrivM => false
    | PrivS => bv_bit (csr_mstatus cs) mstatus_SIE_bit
    | PrivU => true
    end ->
  pm = bv_and (pending_interrupts cs irqs mtime)
    (bv_not (csr_mideleg cs)) ->
  ps = bv_and (pending_interrupts cs irqs mtime) (csr_mideleg cs) ->
  sail_run (with_registers fallback) (Sail.getPendingSet priv) s
    (IrqEquivGetPendingSet.irq_get_pending_result mIE sIE pm ps) s trSet ->
  exists tr,
    sail_run (with_registers fallback) (Sail.dispatchInterrupt priv) s
      (handwritten_priority_groups mIE sIE pm ps) s tr /\
    option_map fst (handwritten_priority_groups mIE sIE pm ps) =
      option_map IrqEquivSelect.sail_interrupt_of
        (select_pending_interrupt cs hpriv irqs mtime).
Proof.
  intros Hpm Hps Hpriv HmIE HsIE HpmSrc HpsSrc Hset.
  destruct (dispatchInterrupt_getPendingSet_six_irq_priority fallback s priv
      mIE sIE pm ps trSet Hpm Hps Hset) as [tr Hdispatch].
  exists tr. split; [exact Hdispatch|].
  eapply handwritten_priority_projects_to_select; eassumption.
Qed.

(** The no-pending case is covered by the same statement: when both group
    picks are None (or their enable latches are false), the right-hand result
    is None. A six_irq_mask is essential here: unsupported pending bits must
    be excluded so the priority functions cannot disagree about a bit that
    the generated findPendingInterrupt intentionally ignores. *)

Lemma selected_irq_bit_is_set m irq :
  pick_highest_irq m = Some irq ->
  bv_bit m (Z.to_N (interrupt_code irq)) = true.
Proof.
  unfold pick_highest_irq.
  intro H. repeat match type of H with
  | context [if ?bit then _ else _] => destruct bit eqn:? in H
  end; try discriminate; injection H as <-; assumption.
Qed.

Definition sail_target_of_source_irq (cs : CsrState) (p : PrivilegeMode) irq :=
  match p with
  | PrivM => ST.Machine
  | PrivS | PrivU =>
      if bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq))
      then ST.Supervisor else ST.Machine
  end.

Local Lemma selected_machine_irq_is_not_delegated pending deleg irq :
  pick_highest_irq (bv_and pending (bv_not deleg)) = Some irq ->
  bv_bit deleg (Z.to_N (interrupt_code irq)) = false.
Proof.
  intro H. apply selected_irq_bit_is_set in H.
  assert (Hbound : (Z.to_N (interrupt_code irq) < 64)%N).
  { destruct irq; vm_compute; reflexivity. }
  rewrite bv_bit_and_64, (bv_bit_not_64 _ _ Hbound) in H.
  apply andb_true_iff in H as [_ H].
  now apply negb_true_iff in H.
Qed.

Local Lemma selected_supervisor_irq_is_delegated pending deleg irq :
  pick_highest_irq (bv_and pending deleg) = Some irq ->
  bv_bit deleg (Z.to_N (interrupt_code irq)) = true.
Proof.
  intro H. apply selected_irq_bit_is_set in H.
  rewrite bv_bit_and_64 in H. now apply andb_true_iff in H as [_ H].
Qed.

Theorem handwritten_priority_matches_interrupt_and_target cs mode irqs mtime :
  let pending := pending_interrupts cs irqs mtime in
  let deleg := csr_mideleg cs in
  let m_enabled := match mode with
    | PrivM => bv_bit (csr_mstatus cs) mstatus_MIE_bit
    | PrivS | PrivU => true end in
  let s_enabled := match mode with
    | PrivM => false
    | PrivS => bv_bit (csr_mstatus cs) mstatus_SIE_bit
    | PrivU => true end in
  handwritten_priority_groups m_enabled s_enabled
    (bv_and pending (bv_not deleg)) (bv_and pending deleg) =
  option_map (fun irq => (IrqEquivSelect.sail_interrupt_of irq,
      sail_target_of_source_irq cs mode irq))
    (select_pending_interrupt cs mode irqs mtime).
Proof.
  intros pending deleg gm gs.
  unfold handwritten_priority_groups, select_pending_interrupt.
  fold pending deleg.
  destruct mode; unfold gm, gs; cbn beta iota zeta.
  - destruct (pick_highest_irq (bv_and pending (bv_not deleg))) as [irq |] eqn:Hm.
    + cbn [option_map sail_target_of_source_irq]; fold deleg.
      now rewrite (selected_machine_irq_is_not_delegated _ _ _ Hm).
    + destruct (pick_highest_irq (bv_and pending deleg)) as [irq |] eqn:Hs;
        cbn [option_map sail_target_of_source_irq]; fold deleg; [|reflexivity].
      now rewrite (selected_supervisor_irq_is_delegated _ _ _ Hs).
  - destruct (pick_highest_irq (bv_and pending (bv_not deleg))) as [irq |] eqn:Hm.
    + cbn [option_map sail_target_of_source_irq]; fold deleg.
      now rewrite (selected_machine_irq_is_not_delegated _ _ _ Hm).
    + destruct (bv_bit (csr_mstatus cs) mstatus_SIE_bit).
      * destruct (pick_highest_irq (bv_and pending deleg)) as [irq |] eqn:Hs;
          cbn [option_map sail_target_of_source_irq]; fold deleg; [|reflexivity].
        now rewrite (selected_supervisor_irq_is_delegated _ _ _ Hs).
      * now rewrite pick_highest_irq_zero.
  - destruct (bv_bit (csr_mstatus cs) mstatus_MIE_bit).
    + destruct (pick_highest_irq (bv_and pending (bv_not deleg))) as [irq |];
        cbn [option_map sail_target_of_source_irq]; fold deleg; [reflexivity |].
      now rewrite pick_highest_irq_zero.
    + now rewrite pick_highest_irq_zero.
Qed.
