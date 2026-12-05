From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivTlbFill Sv39EquivTlbHit Sv39EquivTranslateHit Sv39EquivTlbInvariant.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Definition flush_reg : ST.register := ST.R_vector_64_option_TLB_Entry ST.tlb.

Definition sail_sv39_tlb_keep (asid : option asid_t) (addr : option vaddr)
    (ent : option ST.TLB_Entry) : option ST.TLB_Entry :=
  match ent with
  | Some entry =>
      if Sail.flush_TLB_Entry entry asid None addr ST.S_Stage then None else ent
  | None => None
  end.

Local Definition sail_sv39_clear_slot s i :=
  ST.register_set flush_reg
    (vec_update_dec (ST.register_lookup flush_reg s) i None) s.

Local Definition sail_sv39_flush_slot s asid addr i :=
  match vec_access_dec (ST.register_lookup flush_reg s) i with
  | Some ent =>
      if Sail.flush_TLB_Entry ent asid None addr ST.S_Stage then sail_sv39_clear_slot s i else s
  | None => s
  end.

Local Definition sail_sv39_flush_slot_body asid addr i (_ : unit) : ST.M unit :=
  ST.Defs.bind (ST.Defs.read_reg flush_reg) (fun slots =>
    match vec_access_dec slots i with
    | None => ST.returnM tt
    | Some entry =>
        if Sail.flush_TLB_Entry entry asid None addr ST.S_Stage then
          ST.Defs.bind (ST.Defs.read_reg flush_reg) (fun slots' =>
            ST.Defs.bind (ST.Defs.write_reg flush_reg (vec_update_dec slots' i None))
              (fun _ => ST.returnM (Sail.tlb_flush_callback i)))
        else ST.returnM tt
    end).

Fixpoint sail_sv39_flush_regs_from (count : nat) from asid addr s : ST.regstate :=
  match count with
  | O => s
  | S remaining =>
      sail_sv39_flush_regs_from remaining (from + 1) asid addr (sail_sv39_flush_slot s asid addr from)
  end.

Definition sail_sv39_flush_regs asid addr s := sail_sv39_flush_regs_from 64 0 asid addr s.

Local Lemma sail_sv39_flush_slot_run base size asid addr i s ram :
  exists tr, sail_run (registers_and_pte_reads base size)
    (sail_sv39_flush_slot_body asid addr i tt)
    (s, ram) tt (sail_sv39_flush_slot s asid addr i, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  unfold sail_sv39_flush_slot_body, sail_sv39_flush_slot, sail_sv39_clear_slot, flush_reg.
  destruct (vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s) i)
    as [ent |] eqn:Hslot.
  - destruct (Sail.flush_TLB_Entry ent asid None addr ST.S_Stage) eqn:Hflush.
    + eexists. split.
      * eapply SailRunNext; [reflexivity |]. cbn beta iota. rewrite Hslot, Hflush.
        do 2 (eapply SailRunNext; [reflexivity |]). constructor.
      * reflexivity.
    + eexists. split.
      * eapply SailRunNext; [reflexivity |]. cbn beta iota. rewrite Hslot, Hflush. constructor.
      * reflexivity.
  - eexists. split.
    + eapply SailRunNext; [reflexivity |]. cbn beta iota. rewrite Hslot. constructor.
    + reflexivity.
Qed.

Local Lemma sail_sv39_flush_loop_run base size asid addr count from s ram :
  0 <= from ->
  from + Z.of_nat count <= 64 ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (ST.Defs.foreach_ZM_up' from 63 1 count tt (sail_sv39_flush_slot_body asid addr))
    (s, ram) tt (sail_sv39_flush_regs_from count from asid addr s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  revert from s. induction count as [|count IH]; intros from s Hlo Hhi.
  - cbn [ST.Defs.foreach_ZM_up' sail_sv39_flush_regs_from].
    destruct (from <=? 63); exists [].
    all: split; [constructor | reflexivity].
  - assert (Hg : (from <=? 63) = true) by (apply Z.leb_le; lia).
    cbn [ST.Defs.foreach_ZM_up' sail_sv39_flush_regs_from]. rewrite Hg.
    destruct (sail_sv39_flush_slot_run base size asid addr from s ram) as [tr [Hrun Htrace]].
    destruct (IH (from + 1) (sail_sv39_flush_slot s asid addr from) ltac:(lia) ltac:(lia))
      as [rest [Hrest Hrest_trace]].
    exists (tr ++ rest). split.
    + eapply sail_run_bind; [exact Hrun | exact Hrest].
    + now rewrite ptw_read_txns_app, Htrace, Hrest_trace.
Qed.

Local Definition sail_sv39_flush_read : ST.M (vec (option ST.TLB_Entry) 64) :=
  ST.Defs.read_reg flush_reg.

Local Definition sail_sv39_flush_wrap (loop : ST.M unit) : ST.M unit :=
  ST.Defs.bind sail_sv39_flush_read (fun _ =>
    ST.Defs.bind (ST.Defs.bind0 loop sail_sv39_flush_read) (fun _ => ST.returnM tt)).

Local Opaque ST.Defs.foreach_ZM_up.

Local Lemma sail_sv39_flush_wrap_source asid addr :
  Sail.flush_TLB asid None addr ST.S_Stage =
  sail_sv39_flush_wrap
    (ST.Defs.foreach_ZM_up 0 63 1 tt (sail_sv39_flush_slot_body asid addr)).
Proof. reflexivity. Qed.

Local Transparent ST.Defs.foreach_ZM_up.

Local Lemma sail_sv39_flush_wrap_run base size (loop : ST.M unit) s s' ram loop_tr :
  sail_run (registers_and_pte_reads base size) loop (s, ram) tt (s', ram) loop_tr ->
  ptw_read_txns base size loop_tr = [] ->
  exists tr, sail_run (registers_and_pte_reads base size) (sail_sv39_flush_wrap loop)
    (s, ram) tt (s', ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros Hloop Htrace.
  assert (Hread : forall st,
      exists tr, sail_run (registers_and_pte_reads base size) sail_sv39_flush_read
        (st, ram) (ST.register_lookup flush_reg st) (st, ram) tr /\
        ptw_read_txns base size tr = []).
  { intro st. eexists. split.
    - unfold sail_sv39_flush_read. eapply SailRunNext; [reflexivity | constructor].
    - reflexivity. }
  destruct (Hread s) as [before [Hbefore Hbefore_trace]].
  destruct (Hread s') as [after [Hafter Hafter_trace]].
  exists (before ++ ((loop_tr ++ after) ++ [])). split.
  - unfold sail_sv39_flush_wrap, ST.Defs.bind0.
    eapply sail_run_bind; [exact Hbefore |].
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hloop | exact Hafter].
    + constructor.
  - now rewrite !ptw_read_txns_app, Hbefore_trace, Htrace, Hafter_trace.
Qed.

Theorem sail_sv39_flush_run base size asid addr s ram :
  exists tr, sail_run (registers_and_pte_reads base size) (Sail.flush_TLB asid None addr ST.S_Stage)
    (s, ram) tt (sail_sv39_flush_regs asid addr s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  destruct (sail_sv39_flush_loop_run base size asid addr 64 0 s ram ltac:(lia) ltac:(lia))
    as [loop [Hloop Htrace]].
  rewrite sail_sv39_flush_wrap_source.
  eapply sail_sv39_flush_wrap_run; [exact Hloop | exact Htrace].
Qed.

Local Lemma sail_sv39_flush_slot_view s asid addr i slot :
  0 <= i < 64 -> 0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup flush_reg (sail_sv39_flush_slot s asid addr i)) slot =
  if Z.eq_dec slot i then
    sail_sv39_tlb_keep asid addr (vec_access_dec (ST.register_lookup flush_reg s) slot)
  else vec_access_dec (ST.register_lookup flush_reg s) slot.
Proof.
  intros Hi Hslot.
  unfold sail_sv39_flush_slot, sail_sv39_tlb_keep, sail_sv39_clear_slot.
  destruct (Z.eq_dec slot i) as [-> | Hneq].
  - destruct (vec_access_dec (ST.register_lookup flush_reg s) i) as [ent |] eqn:Hent; [|exact Hent].
    destruct (Sail.flush_TLB_Entry ent asid None addr ST.S_Stage); [|exact Hent].
    rewrite ST.register_lookup_set, sv39_vec_access_dec_update by assumption.
    destruct (Z.eq_dec i i); congruence.
  - destruct (vec_access_dec (ST.register_lookup flush_reg s) i) as [ent |]; [|reflexivity].
    destruct (Sail.flush_TLB_Entry ent asid None addr ST.S_Stage); [|reflexivity].
    rewrite ST.register_lookup_set, sv39_vec_access_dec_update by assumption.
    destruct (Z.eq_dec slot i) as [Heq | Hne]; [contradiction |].
    reflexivity.
Qed.

Local Lemma sail_sv39_flush_regs_from_view count asid addr s from slot :
  0 <= from -> from + Z.of_nat count <= 64 -> 0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup flush_reg (sail_sv39_flush_regs_from count from asid addr s)) slot =
  if decide (from <= slot < from + Z.of_nat count) then
    sail_sv39_tlb_keep asid addr (vec_access_dec (ST.register_lookup flush_reg s) slot)
  else vec_access_dec (ST.register_lookup flush_reg s) slot.
Proof.
  revert from s. induction count as [|count IH]; intros from s Hlo Hhi Hslot.
  - cbn [sail_sv39_flush_regs_from].
    destruct (decide (from <= slot < from + Z.of_nat 0)); [lia | reflexivity].
  - cbn [sail_sv39_flush_regs_from].
    rewrite IH, sail_sv39_flush_slot_view by lia.
    destruct (decide (from + 1 <= slot < from + 1 + Z.of_nat count));
      destruct (decide (from <= slot < from + Z.of_nat (S count)));
      destruct (Z.eq_dec slot from); try lia; reflexivity.
Qed.

Theorem sail_sv39_flush_slots asid addr s slot :
  0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup flush_reg (sail_sv39_flush_regs asid addr s)) slot =
  sail_sv39_tlb_keep asid addr (vec_access_dec (ST.register_lookup flush_reg s) slot).
Proof.
  intro Hslot. unfold sail_sv39_flush_regs.
  rewrite sail_sv39_flush_regs_from_view by lia.
  destruct (decide (0 <= slot < 0 + Z.of_nat 64)); [reflexivity | lia].
Qed.

Lemma sail_sv39_flush_survivor asid addr s slot sent :
  0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup flush_reg (sail_sv39_flush_regs asid addr s)) slot = Some sent ->
  vec_access_dec (ST.register_lookup flush_reg s) slot = Some sent /\
  Sail.flush_TLB_Entry sent asid None addr ST.S_Stage = false.
Proof.
  intros Hbounds Hslot. rewrite sail_sv39_flush_slots in Hslot by exact Hbounds.
  unfold sail_sv39_tlb_keep in Hslot.
  destruct (vec_access_dec (ST.register_lookup flush_reg s) slot) as [old |]; [|discriminate].
  destruct (Sail.flush_TLB_Entry old asid None addr ST.S_Stage) eqn:Hkeep; [discriminate |].
  now injection Hslot as <-.
Qed.

Lemma sv39_flush_all_va_retains_witness (tlb : TlbState) e sent asid :
  e ∈ tlb ->
  R_sv39_tlb_entry e sent ->
  (forall a, asid = Some a -> tlb_asid e = a -> ST.TLB_Entry_global sent = tlb_global e) ->
  Sail.flush_TLB_Entry sent asid None None ST.S_Stage = false ->
  e ∈ sfence_vma_filter None asid tlb.
Proof.
  intros Hin Hentry Hglobal Hkeep.
  unfold Sail.flush_TLB_Entry in Hkeep.
  rewrite (sv39_tlb_stage _ _ Hentry), (sv39_tlb_asid _ _ Hentry) in Hkeep.
  destruct asid as [a |]; [|discriminate].
  change ((@eq_vec 16 (tlb_asid e) a && negb (ST.TLB_Entry_global sent)) && true = false)%bool in Hkeep.
  unfold sfence_vma_filter. apply elem_of_filter. split; [|exact Hin].
  destruct (decide (tlb_asid e = a)) as [Heq | Hneq].
  - assert (Htest : @eq_vec 16 (tlb_asid e) a = true) by now apply eq_vec_true_iff.
    rewrite Htest, (Hglobal a eq_refl Heq) in Hkeep.
    rewrite bool_decide_eq_true_2 by exact Heq.
    now destruct (tlb_global e).
  - rewrite bool_decide_eq_false_2 by exact Hneq.
    now rewrite !andb_false_r.
Qed.

(** Related entries carry the same ASID and effective G bit. *)
Theorem sv39_flush_all_va_preserves_tlb asid tlb s :
  R_sv39_tlb_well_formed tlb s ->
  R_sv39_tlb_well_formed (sfence_vma_filter None asid tlb) (sail_sv39_flush_regs asid None s).
Proof.
  intros [Hrel Hwf]. split.
  - intros slot sent Hbounds Hslot Hstage.
    destruct (sail_sv39_flush_survivor asid None s slot sent Hbounds Hslot) as [Hbefore Hkeep].
    destruct (Hrel slot sent Hbounds Hbefore Hstage) as [e [Hin Hentry]].
    exists e. split; [|exact Hentry].
    apply (sv39_flush_all_va_retains_witness tlb e sent asid Hin
      (sv39_tlb_hit_lookup _ _ Hentry)); [|exact Hkeep].
    intros a Hasid Hsame. exact (sv39_tlb_hit_global _ _ Hentry).
  - intros slot sent Hbounds Hslot Hstage.
    destruct (sail_sv39_flush_survivor asid None s slot sent Hbounds Hslot) as [Hbefore _].
    exact (Hwf slot sent Hbounds Hbefore Hstage).
Qed.

Corollary sail_sv39_flush_all_establishes base size tlb s ram :
  R_sv39_tlb_well_formed tlb s ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.flush_TLB None None None ST.S_Stage)
      (s, ram) tt (sail_sv39_flush_regs None None s, ram) tr /\
    ptw_read_txns base size tr = [] /\
    R_sv39_tlb_well_formed (sfence_vma_filter None None tlb) (sail_sv39_flush_regs None None s).
Proof.
  intro Hwf.
  destruct (sail_sv39_flush_run base size None None s ram) as [tr [Hrun Htrace]].
  exists tr. split; [exact Hrun |]. split; [exact Htrace |].
  now apply sv39_flush_all_va_preserves_tlb.
Qed.
(** In an all-address, ASID-specific flush, a represented entry with that
    ASID survives on each side exactly when that side treats it as global. *)
Theorem sv39_flush_all_va_selected_asid_retention (tlb : TlbState) e sent a :
  e ∈ tlb ->
  R_sv39_tlb_entry e sent ->
  tlb_asid e = a ->
  (Sail.flush_TLB_Entry sent (Some a) None None ST.S_Stage = false <->
    ST.TLB_Entry_global sent = true) /\
  (e ∈ sfence_vma_filter None (Some a) tlb <-> tlb_global e = true).
Proof.
  intros Hin Hentry Hsame. split.
  - unfold Sail.flush_TLB_Entry.
    rewrite (sv39_tlb_stage _ _ Hentry), (sv39_tlb_asid _ _ Hentry), Hsame.
    change (((@eq_vec 16 a a && negb (ST.TLB_Entry_global sent)) && true)%bool = false <->
      ST.TLB_Entry_global sent = true).
    assert (Htest : @eq_vec 16 a a = true) by now apply eq_vec_true_iff.
    rewrite Htest. now destruct (ST.TLB_Entry_global sent).
  - unfold sfence_vma_filter. rewrite elem_of_filter.
    rewrite bool_decide_eq_true_2 by exact Hsame.
    destruct (tlb_global e); cbn; intuition discriminate.
Qed.
