From Stdlib Require Import List String ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivPteBusFault.

Import ListNotations Sv39EquivPteRead Sv39EquivWalkRun.
Open Scope Z_scope.

(** Inject an abort only for a recognized PTE request selected by the
    address predicate. All other effects use the existing handler. *)
Definition pte_effect_will_abort base size (abort_at : paddr -> bool)
    {A} (oc : SI.outcome (fun _ => ST.exception) A) : bool :=
  match oc with
  | SI.MemRead req =>
      match pte_ram_read_access base size req with
      | Some (pa, _, _) => abort_at pa
      | None => false
      end
  | _ => false
  end.

Definition pte_event_will_abort base size abort_at
    (ev : SI.iEvent (fun _ => ST.exception)) : bool :=
  match ev with SI.IEvent oc _ => pte_effect_will_abort base size abort_at oc end.

Definition registers_and_pte_abort base size (abort_at : paddr -> bool) :
    effect_handler_on (ST.regstate * RamState) :=
  fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * RamState)) with
    | SI.MemRead req => fun sr =>
        if pte_effect_will_abort base size abort_at (SI.MemRead req) then
          Some (inr tt, sr)
        else registers_and_pte_reads base size _ (SI.MemRead req) sr
    | eff => registers_and_pte_reads base size _ eff
    end.

Lemma registers_and_pte_abort_reject_extra base size abort_at :
  forall T (e : ST.exception) sr,
    registers_and_pte_abort base size abort_at T (SI.ExtraOutcome e) sr = None.
Proof. reflexivity. Qed.

Lemma registers_and_pte_abort_request base size abort_at pa sr :
  range_contains base size pa W8 = true ->
  abort_at pa = true ->
  registers_and_pte_abort base size abort_at _ (SI.MemRead (pte_read_request pa)) sr =
    Some (inr tt, sr).
Proof.
  intros Hrange Habort.
  cbn [registers_and_pte_abort pte_effect_will_abort].
  now rewrite pte_read_request_access, Habort.
Qed.

Lemma registers_and_pte_abort_agree base size abort_at T
    (oc : SI.outcome (fun _ => ST.exception) T) sr :
  pte_effect_will_abort base size abort_at oc = false ->
  registers_and_pte_abort base size abort_at T oc sr =
    registers_and_pte_reads base size T oc sr.
Proof.
  destruct oc; intro H; try reflexivity.
  cbn [registers_and_pte_abort]. now rewrite H.
Qed.

Lemma registers_and_pte_abort_lift base size abort_at A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_pte_reads base size) m sr v sr' tr ->
  Forall (fun ev => pte_event_will_abort base size abort_at ev = false) tr ->
  sail_run (registers_and_pte_abort base size abort_at) m sr v sr' tr.
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH]; intro Htrace.
  - constructor.
  - inversion Htrace as [|? ? Hhead Htail]; subst.
    econstructor.
    + rewrite registers_and_pte_abort_agree; [exact Hhandle | exact Hhead].
    + now apply IH.
Qed.

Lemma registers_and_pte_abort_lift_on_read_trace base size abort_at A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_pte_reads base size) m sr v sr' tr ->
  (forall pa w kind pte,
    List.In (BusLoad pa w kind, BusOk pte) (ptw_read_txns base size tr) ->
    abort_at pa = false) ->
  sail_run (registers_and_pte_abort base size abort_at) m sr v sr' tr.
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH]; intro Hreads.
  - constructor.
  - change (forall pa w kind pte,
      List.In (BusLoad pa w kind, BusOk pte)
        (pte_ram_read_txns base size (SI.IEvent oc answer) ++ ptw_read_txns base size trace) ->
      abort_at pa = false) in Hreads.
    econstructor.
    + rewrite registers_and_pte_abort_agree; [exact Hhandle |].
      destruct oc; try reflexivity.
      destruct s0 as [s ram].
      cbn [registers_and_pte_reads with_pte_ram_reads] in Hhandle.
      cbn [pte_effect_will_abort].
      lazymatch goal with
      | |- context [pte_ram_read_access base size ?req] =>
        destruct (pte_ram_read_access base size req) as [[[pa w] kind] |] eqn:Haccess
      end; [|reflexivity].
      injection Hhandle as <- <-.
      eapply Hreads. apply in_or_app. left.
      cbn [pte_ram_read_txns]. rewrite Haccess. now left.
    + apply IH. intros pa w kind pte Hread.
      apply (Hreads pa w kind pte), in_or_app. now right.
Qed.

Lemma registers_and_pte_abort_lift_no_pte_reads base size abort_at A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_pte_reads base size) m sr v sr' tr ->
  ptw_read_txns base size tr = [] ->
  sail_run (registers_and_pte_abort base size abort_at) m sr v sr' tr.
Proof.
  intros Hrun Htrace.
  eapply registers_and_pte_abort_lift_on_read_trace; [exact Hrun |].
  intros pa w kind pte Hread. now rewrite Htrace in Hread.
Qed.

Local Lemma pte_abort_bind {S A B} (handle : effect_handler_on S)
    (m : ST.M A) (k : A -> ST.M B) s msg tr :
  pte_sail_failure handle m s msg tr ->
  pte_sail_failure handle (ST.Defs.bind m k) s msg tr.
Proof.
  induction 1; cbn [ST.Defs.bind ST.Interface.iMon_bind]; econstructor; eassumption.
Qed.

Local Ltac solve_lift_prefix no_extra effect Hhandle IH :=
  destruct effect; try solve [rewrite no_extra in Hhandle; discriminate];
  cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
    ST.Defs.bind ST.Interface.iMon_bind];
  (econstructor; [exact Hhandle | now apply IH]).

Local Lemma pte_abort_prefix_lift {S A R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.MR R R) s a sm tm msg tf :
  sail_run handle m s a sm tm ->
  pte_sail_failure handle (ST.Defs.catch_early_return (k a)) sm msg tf ->
  pte_sail_failure handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR m) k))
    s msg (tm ++ tf).
Proof.
  induction 1 as [|T oc f st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - solve_lift_prefix no_extra oc Hhandle IH.
Qed.

Local Lemma pte_abort_prefix_lift3 {S A B C R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (k : C -> ST.MR R R)
    s a sm tm msg tf :
  sail_run handle m s a sm tm ->
  pte_sail_failure handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (f a) g) k))
    sm msg tf ->
  pte_sail_failure handle
    (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) k))
    s msg (tm ++ tf).
Proof.
  induction 1 as [|T oc h st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - solve_lift_prefix no_extra oc Hhandle IH.
Qed.

Local Lemma pte_abort_lift4 {S A B C D R} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (h : C -> ST.MR R D)
    (k : D -> ST.MR R R) s msg tr :
  pte_sail_failure handle m s msg tr ->
  pte_sail_failure handle
    (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind
      (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k)) s msg tr.
Proof.
  induction 1 as [error resume st | T oc resume st v st' error trace Hhandle Hfail IH].
  - constructor.
  - solve_lift_prefix no_extra oc Hhandle IH.
Qed.

Local Lemma pte_abort_add_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma pte_abort_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

(** The generated aligned checked RAM PTE read reaches [exit] after the
    PMA, PMP and MMIO checks and records the attempted W8 transaction. *)
Theorem sail_read_pte_ram_abort_prefix {S} (handle : effect_handler_on S)
    base size pa st info tpma tpmp tmmio :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  (forall T (e : ST.exception) sr, handle T (SI.ExtraOutcome e) sr = None) ->
  Z.rem (bv_unsigned pa) 8 = 0 ->
  range_contains base size pa W8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    st (Values.Ok info) st tpma ->
  sail_run handle (Sail.pmpCheck addr 8 access ST.Supervisor) st None st tpmp ->
  sail_run handle (Sail.within_mmio_readable addr 8) st false st tmmio ->
  handle _ (SI.MemRead (pte_read_request pa)) st = Some (inr tt, st) ->
  pte_sail_failure handle (Sail.read_pte addr 8) st "exit"%string
    (tpma ++ tpmp ++ tmmio ++ [pte_abort_event pa]) /\
  pte_abort_event_txns base size (pte_abort_event pa) = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros access addr Hextra Halign Hrange Hpma Hpmp Hmmio Habort.
  destruct (sail_pte_ram_abort_prefix handle pa st st base size Habort Hrange)
    as [Hread Htxn]. split; [|exact Htxn].
  unfold Sail.read_pte, Sail.mem_read, Sail.mem_read_priv_meta.
  cbn beta iota zeta.
  apply pte_abort_bind, pte_abort_bind.
  unfold Sail.checked_mem_read.
  eapply pte_abort_prefix_lift; [exact Hextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  lazymatch goal with
  | |- context [Sail.split_misaligned ?a ?width ?exp ?spl] =>
    replace (Sail.split_misaligned a width exp spl) with (ST.returnM (1, 8))
      by (symmetry; exact (sail_split_misaligned_aligned8 pa exp spl Halign))
  end.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite pte_abort_assert_true, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 8) with 0. rewrite !pte_abort_add_zero.
  eapply pte_abort_prefix_lift3; [exact Hextra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply pte_abort_prefix_lift3; [exact Hextra | exact Hmmio |].
  cbn beta iota zeta.
  eapply pte_abort_lift4; [exact Hextra | exact Hread].
Qed.

(** Reuse the protection runs of the ordinary handler. They issue no
    PTE reads, so injecting the abort leaves those effects unchanged. *)
Corollary sail_read_pte_injected_ram_abort base size abort_at pa sr info tpma tpmp tmmio :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  Z.rem (bv_unsigned pa) 8 = 0 ->
  range_contains base size pa W8 = true ->
  abort_at pa = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    sr (Values.Ok info) sr tpma ->
  ptw_read_txns base size tpma = [] ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 access ST.Supervisor) sr None sr tpmp ->
  ptw_read_txns base size tpmp = [] ->
  sail_run (registers_and_pte_reads base size)
    (Sail.within_mmio_readable addr 8) sr false sr tmmio ->
  ptw_read_txns base size tmmio = [] ->
  pte_sail_failure (registers_and_pte_abort base size abort_at)
    (Sail.read_pte addr 8) sr "exit"%string
    (tpma ++ tpmp ++ tmmio ++ [pte_abort_event pa]) /\
  pte_abort_event_txns base size (pte_abort_event pa) = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros access addr Halign Hrange Habort Hpma Htpma Hpmp Htpmp Hmmio Htmmio.
  eapply (sail_read_pte_ram_abort_prefix (registers_and_pte_abort base size abort_at)
    base size pa sr info tpma tpmp tmmio).
  - apply registers_and_pte_abort_reject_extra.
  - exact Halign.
  - exact Hrange.
  - eapply registers_and_pte_abort_lift_no_pte_reads; [exact Hpma | exact Htpma].
  - eapply registers_and_pte_abort_lift_no_pte_reads; [exact Hpmp | exact Htpmp].
  - eapply registers_and_pte_abort_lift_no_pte_reads; [exact Hmmio | exact Htmmio].
  - now apply registers_and_pte_abort_request.
Qed.
