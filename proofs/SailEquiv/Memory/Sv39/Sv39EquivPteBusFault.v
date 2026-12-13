From Stdlib Require Import List String ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter SailEarlyReturn
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivProtectedPte.

Import ListNotations Sv39EquivPteRead Sv39EquivWalkRun.
Open Scope Z_scope.

(** Keep the executed prefix when the computation ends with [GenericFail].
    Such a trace records the attempted memory operation. The terminal
    outcome itself has no event value, as its response type is [False]. *)
Inductive pte_sail_failure {State A} (handle : effect_handler_on State) :
    ST.M A -> State -> string -> list (SI.iEvent (fun _ => ST.exception)) -> Prop :=
| PteSailFailureStop msg k s :
    pte_sail_failure handle (SI.Next (SI.GenericFail msg) k) s msg []
| PteSailFailureStep T (oc : SI.outcome (fun _ => ST.exception) T) k s answer s' msg trace :
    handle T oc s = Some (answer, s') ->
    pte_sail_failure handle (k answer) s' msg trace ->
    pte_sail_failure handle (SI.Next oc k) s msg (SI.IEvent oc answer :: trace).

Definition pte_abort_event (pa : paddr) : SI.iEvent (fun _ => ST.exception) :=
  SI.IEvent (SI.MemRead (pte_read_request pa)) (inr tt).

(** The Sail concurrency interface can return an abort to the PTE RAM
    read, but the generated continuation turns the abort into [exit].
    The outcome of [GenericFail] is [False], so no handler can resume it. *)
Local Lemma pte_eval_next {State A T} (handle : effect_handler_on State)
    (oc : SI.outcome (fun _ => ST.exception) T) (k : T -> ST.M A) (s : State) fuel :
  run_sail (S fuel) handle (SI.Next oc k) s =
    match handle T oc s with
    | None => inr (effect_error oc)
    | Some (answer, s') =>
        match run_sail fuel handle (k answer) s' with
        | inr err => inr err
        | inl (r, finish, trace) => inl (r, finish, SI.IEvent oc answer :: trace)
        end
    end.
Proof. reflexivity. Qed.

Lemma pte_sail_failure_eval {State A} (handle : effect_handler_on State)
    (m : ST.M A) start msg tr :
  pte_sail_failure handle m start msg tr ->
  forall extra, run_sail (S (List.length tr + extra)%nat) handle m start =
    inr (SailFailure msg).
Proof.
  induction 1 as [msg k s | T oc k s answer s' msg trace Hhandle Hfail IH]; intro extra.
  - cbn [List.length Nat.add run_sail].
    destruct (handle False (SI.GenericFail msg) s) as [[impossible state] |].
    + destruct impossible.
    + reflexivity.
  - cbn [List.length Nat.add].
    now rewrite pte_eval_next, Hhandle, IH.
Qed.

Local Lemma sail_pte_ram_abort_terminates {State} (handle : effect_handler_on State)
    (pa : paddr) s s' :
  handle _ (SI.MemRead (pte_read_request pa)) s = Some (inr tt, s') ->
  pte_sail_failure handle
    (Sail.read_ram ST.Read_plain (ST.Load ST.PageTableEntry) (ST.Physaddr pa) 8 false)
    s "exit"%string [pte_abort_event pa].
Proof.
  intro Habort. unfold Sail.read_ram, pte_abort_event, Sail.__id.
  eapply PteSailFailureStep; [exact Habort |]. constructor.
Qed.

Theorem sail_pte_ram_abort_exits {State} (handle : effect_handler_on State)
    (pa : paddr) s s' fuel :
  handle _ (SI.MemRead (pte_read_request pa)) s = Some (inr tt, s') ->
  run_sail (S (S fuel)) handle
    (Sail.read_ram ST.Read_plain (ST.Load ST.PageTableEntry) (ST.Physaddr pa) 8 false) s =
    inr (SailFailure "exit"%string).
Proof.
  intros Habort.
  exact (pte_sail_failure_eval _ _ _ _ _ (sail_pte_ram_abort_terminates handle pa s s' Habort) fuel).
Qed.

Local Lemma ptw_run_sound_for_evaluator {State A} (handle : effect_handler_on State)
    (m : ST.M A) start result finish tr :
  sail_run handle m start result finish tr ->
  forall extra, run_sail (S (List.length tr + extra)%nat) handle m start = inl (result, finish, tr).
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH]; intro extra.
  - reflexivity.
  - cbn [List.length Nat.add].
    now rewrite pte_eval_next, Hhandle, IH.
Qed.

(** A completed run and a terminal failure cannot coexist for the same
    computation, handler, and starting state. *)
Theorem pte_sail_failure_excludes_run {State A} (handle : effect_handler_on State)
    (m : ST.M A) start msg prefix v finish tr :
  pte_sail_failure handle m start msg prefix ->
  ~ sail_run handle m start v finish tr.
Proof.
  intros Hfail Hrun.
  pose proof (pte_sail_failure_eval _ _ _ _ _ Hfail (List.length tr)) as Hterminal.
  pose proof (ptw_run_sound_for_evaluator _ _ _ _ _ _ Hrun (List.length prefix)) as Hresult.
  rewrite (Nat.add_comm (List.length prefix) (List.length tr)) in Hterminal.
  congruence.
Qed.

Theorem sail_pte_ram_abort_has_no_run {State} (handle : effect_handler_on State)
    (pa : paddr) s s' result final tr :
  handle _ (SI.MemRead (pte_read_request pa)) s = Some (inr tt, s') ->
  ~ sail_run handle
    (Sail.read_ram ST.Read_plain (ST.Load ST.PageTableEntry) (ST.Physaddr pa) 8 false)
    s result final tr.
Proof.
  intros Habort.
  exact (pte_sail_failure_excludes_run handle _ s "exit"%string [pte_abort_event pa]
    result final tr (sail_pte_ram_abort_terminates handle pa s s' Habort)).
Qed.

Local Lemma pte_ram_event_has_no_fault base size ev req :
  ~ In (req, BusFault) (pte_ram_read_txns base size ev).
Proof.
  destruct ev as [A oc ans]. destruct oc; cbn [pte_ram_read_txns]; try tauto.
  destruct ans as [[data tags] | []]; cbn [pte_ram_read_txns]; [|tauto].
  lazymatch goal with
  | |- context [pte_ram_read_access base size ?mr] =>
      destruct (pte_ram_read_access base size mr) as [[[pa w] k]|]
  end; cbn; intuition discriminate.
Qed.

(** The current completed-run projection has no representation for a
    failed PTE bus transaction, independently of the effect handler. *)
Theorem sv39_projected_ptw_has_no_bus_fault base size tr req :
  ~ In (req, BusFault) (ptw_read_txns base size tr).
Proof.
  intros Hin. unfold ptw_read_txns in Hin.
  apply in_flat_map in Hin as [ev [_ Hev]].
  exact (pte_ram_event_has_no_fault base size ev req Hev).
Qed.

(** After PMP and PMA pass, the RocqVM relation admits a PTE bus fault.
    Its singleton bus trace cannot be recovered by the existing Sail
    projection. The claim is about the attempted transaction as well as
    the architectural access fault. *)
Theorem sv39_ptw_bus_fault_requires_new_observation cfg cs priv access va
    level table base size :
  let pa := sv39_walk_pte_address va level table in
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  let txns := [(BusLoad pa W8 RPTW, BusFault)] in
  sv39_ptw cfg cs priv access va level (bv_unsigned table) txns
    None (Some (access_fault_exc access)) /\
  (forall tr, ptw_read_txns base size tr <> txns).
Proof.
  intros pa Hpmp Hpma txns. split.
  - subst pa txns. now apply PTW_BusFault.
  - intros tr Htrace.
    apply (sv39_projected_ptw_has_no_bus_fault base size tr (BusLoad pa W8 RPTW)).
    rewrite Htrace. now left.
Qed.

Definition pte_abort_event_txns base size
    (ev : SI.iEvent (fun _ => ST.exception)) : list BusTxn :=
  match ev with
  | SI.IEvent (SI.MemRead req) (inr tt) =>
      match pte_ram_read_access base size req with
      | Some (pa, w, kind) => [(BusLoad pa w kind, BusFault)]
      | None => []
      end
  | _ => []
  end.

Theorem sail_pte_ram_abort_prefix {State} (handle : effect_handler_on State)
    (pa : paddr) s s' base size :
  handle _ (SI.MemRead (pte_read_request pa)) s = Some (inr tt, s') ->
  range_contains base size pa W8 = true ->
  pte_sail_failure handle
    (Sail.read_ram ST.Read_plain (ST.Load ST.PageTableEntry) (ST.Physaddr pa) 8 false)
    s "exit"%string [pte_abort_event pa] /\
  pte_abort_event_txns base size (pte_abort_event pa) = [(BusLoad pa W8 RPTW, BusFault)].
Proof.
  intros Habort Hrange. split.
  - eapply sail_pte_ram_abort_terminates. exact Habort.
  - unfold pte_abort_event, pte_abort_event_txns.
    now rewrite pte_read_request_access.
Qed.

Local Lemma pte_mmio_add_addr_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma pte_mmio_assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma run_pte_mmio_lift {State A B C D R} (handler : effect_handler_on State)
    (no_extra : forall T (e : ST.exception) st, handler T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (h : C -> ST.MR R D)
    (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handler m s a sm tm ->
  sail_run handler (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k))
    sm r s' tk ->
  sail_run handler (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc fx st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

(** The aligned checked PTE read propagates a device's guest error
    through its MMIO branch after successful protection checks. *)
Theorem sail_read_pte_mmio_error base size pa s ram info fault
    tpma tpmp tmmio tread :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  Z.rem (bv_unsigned pa) 8 = 0 ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) tpma ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 access ST.Supervisor) (s, ram) None (s, ram) tpmp ->
  sail_run (registers_and_pte_reads base size)
    (Sail.within_mmio_readable addr 8) (s, ram) true (s, ram) tmmio ->
  sail_run (registers_and_pte_reads base size)
    (Sail.mmio_read access addr 8) (s, ram) (Values.Err fault) (s, ram) tread ->
  sail_run (registers_and_pte_reads base size) (Sail.read_pte addr 8)
    (s, ram) (Values.Err fault) (s, ram) (tpma ++ tpmp ++ tmmio ++ tread).
Proof.
  intros access addr Halign Hpma Hpmp Hmmio Hread.
  apply sail_read_pte_checked_error.
  rewrite <- (app_nil_r tread).
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned8 by exact Halign.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite pte_mmio_assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 8) with 0. rewrite !pte_mmio_add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_pte_mmio_lift; [intros; reflexivity | exact Hread | constructor].
Qed.

(** A bus failure at any level prevents exact translation trace agreement,
    including when earlier levels read PTEs successfully. *)
Corollary sv39_translate_bus_fault_requires_new_observation cfg cs tlb priv access va
    pa txns base size :
  translation_active cs (effective_priv cs priv access) = true ->
  sv39_va_canonical va = true ->
  sv39_ptw cfg cs (effective_priv cs priv access) access va 2
    (satp_ppn (csr_satp cs)) txns None (Some (access_fault_exc access)) ->
  In (BusLoad pa W8 RPTW, BusFault) txns ->
  translate_addr cfg cs tlb priv access va txns (TransFault (access_fault_exc access)) /\
  (forall tr, ptw_read_txns base size tr <> txns).
Proof.
  intros Hactive Hcanon Hwalk Hbus. split.
  - now apply Trans_PtwFault.
  - intros tr <-.
    exact (sv39_projected_ptw_has_no_bus_fault base size tr _ Hbus).
Qed.

(** A W8 read eight bytes into CLINT is a device fault at hart zero.
    The built-in MMIO path reads registers and returns a guest error.
    Reaching this branch from [read_pte] requires a PMA configuration
    permitting PTE reads in CLINT and a matching PMP permission. *)
Theorem sail_clint_pte_mmio_access_fault base size s ram :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  let pa := ST.Physaddr (Z_to_bv 64 0x02000008) in
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.mmio_read (ST.Load ST.PageTableEntry) pa 8)
      (s, ram) (Values.Err (pa, ST.E_Load_Access_Fault tt)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hhart pa.
  assert (Hwithin : exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.within_clint pa 8)
      (s, ram) true (s, ram) tr /\ ptw_read_txns base size tr = []).
  { unfold Sail.within_clint.
    change (negb Sail.plat_have_clint) with false.
    eexists. split.
    - eapply SailRunNext; [reflexivity |].
      cbn beta zeta. rewrite Hhart. constructor.
    - reflexivity. }
  destruct Hwithin as [tr [Hrun Htrace]].
  eexists. split.
  - unfold Sail.mmio_read. eapply sail_run_bind; [exact Hrun |].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
    constructor.
  - rewrite ptw_read_txns_app, Htrace. reflexivity.

Qed.
