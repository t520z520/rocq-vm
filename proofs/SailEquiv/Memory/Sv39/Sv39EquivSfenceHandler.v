From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun FenceEquiv Sv39EquivTlbFlush.

Import ListNotations.
Open Scope Z_scope.

Module Flush := Sv39EquivTlbFlush.

Local Lemma sfence_flush_slot_run asid addr i s :
  exists tr, sail_run sfence_handler (Flush.sail_sv39_flush_slot_body asid addr i tt)
    s tt (Flush.sail_sv39_flush_slot s asid addr i) tr.
Proof.
  unfold Flush.sail_sv39_flush_slot_body, Flush.sail_sv39_flush_slot,
    Flush.sail_sv39_clear_slot, Flush.flush_reg.
  destruct (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s) i)
    as [ent |] eqn:Hslot.
  - destruct (Sail.flush_TLB_Entry ent asid None addr ST.S_Stage) eqn:Hflush.
    + eexists. eapply SailRunNext; [reflexivity |]. cbn beta iota.
      rewrite Hslot, Hflush. do 2 (eapply SailRunNext; [reflexivity |]). constructor.
    + eexists. eapply SailRunNext; [reflexivity |]. cbn beta iota.
      rewrite Hslot, Hflush. constructor.
  - eexists. eapply SailRunNext; [reflexivity |]. cbn beta iota.
    rewrite Hslot. constructor.
Qed.

Local Lemma sfence_flush_loop_run asid addr count from s :
  0 <= from ->
  from + Z.of_nat count <= 64 ->
  exists tr, sail_run sfence_handler
    (ST.Defs.foreach_ZM_up' from 63 1 count tt (Flush.sail_sv39_flush_slot_body asid addr))
    s tt (sail_sv39_flush_regs_from count from asid addr s) tr.
Proof.
  revert from s. induction count as [|count IH]; intros from s Hlo Hhi.
  - cbn [ST.Defs.foreach_ZM_up' sail_sv39_flush_regs_from].
    destruct (from <=? 63); exists []; constructor.
  - assert (Hguard : (from <=? 63) = true) by (apply Z.leb_le; lia).
    cbn [ST.Defs.foreach_ZM_up' sail_sv39_flush_regs_from]. rewrite Hguard.
    destruct (sfence_flush_slot_run asid addr from s) as [tr Hrun].
    destruct (IH (from + 1) (Flush.sail_sv39_flush_slot s asid addr from) ltac:(lia) ltac:(lia))
      as [rest Hrest].
    exists (tr ++ rest). eapply sail_run_bind; [exact Hrun | exact Hrest].
Qed.

Local Lemma sfence_flush_wrap_run (loop : ST.M unit) s s' tr :
  sail_run sfence_handler loop s tt s' tr ->
  exists full, sail_run sfence_handler (Flush.sail_sv39_flush_wrap loop) s tt s' full.
Proof.
  intro Hloop. unfold Flush.sail_sv39_flush_wrap, ST.Defs.bind0.
  assert (Hread : forall st,
      exists t, sail_run sfence_handler Flush.sail_sv39_flush_read
        st (ST.register_lookup Flush.flush_reg st) st t).
  { intro st. eexists. unfold Flush.sail_sv39_flush_read.
    eapply SailRunNext; [reflexivity | constructor]. }
  destruct (Hread s) as [before Hbefore].
  destruct (Hread s') as [after Hafter].
  exists (before ++ ((tr ++ after) ++ [])).
  eapply sail_run_bind; [exact Hbefore |].
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hloop | exact Hafter].
  - constructor.
Qed.

Theorem sail_sv39_flush_sfence_handler_run asid addr s :
  exists tr, sail_run sfence_handler (Sail.flush_TLB asid None addr ST.S_Stage)
    s tt (sail_sv39_flush_regs asid addr s) tr.
Proof.
  destruct (sfence_flush_loop_run asid addr 64 0 s ltac:(lia) ltac:(lia)) as [loop Hloop].
  rewrite Flush.sail_sv39_flush_wrap_source.
  eapply sfence_flush_wrap_run. exact Hloop.
Qed.

Corollary sail_sv39_flush_regs_frame asid addr s q :
  q <> sail_tlb_reg ->
  ST.register_lookup q (sail_sv39_flush_regs asid addr s) = ST.register_lookup q s.
Proof.
  intro Hq.
  destruct (sail_sv39_flush_sfence_handler_run asid addr s) as [tr Hrun].
  exact (sfence_run_frames q _ _ _ _ _ Hq Hrun).
Qed.
