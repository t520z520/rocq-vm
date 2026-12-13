From Stdlib Require Import List String ZArith Lia.
From SailStdpp Require Import Values Operators_mwords Instances.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39Equiv Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivPteBusFault.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

(** A terminal monadic failure propagates through a continuation without
    executing it. Successful effects before that failure stay in its prefix. *)
Lemma pte_failure_bind {State A B} (handle : effect_handler_on State)
    (m : ST.M A) (k : A -> ST.M B) s msg tr :
  pte_sail_failure handle m s msg tr ->
  pte_sail_failure handle (ST.Defs.bind m k) s msg tr.
Proof.
  induction 1.
  - constructor.
  - econstructor; eassumption.
Qed.

Lemma pte_run_then_failure {State A B} (handle : effect_handler_on State)
    (m : ST.M A) (k : A -> ST.M B) s v s' tr msg failing :
  sail_run handle m s v s' tr ->
  pte_sail_failure handle (k v) s' msg failing ->
  pte_sail_failure handle (ST.Defs.bind m k) s msg (tr ++ failing).
Proof.
  induction 1; intro Hfail.
  - exact Hfail.
  - econstructor; [eassumption | now apply IHsail_run].
Qed.

Lemma pte_failure_catch_lift {State A R} (handle : effect_handler_on State)
    (reject_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.MR R R) s msg tr :
  pte_sail_failure handle m s msg tr ->
  pte_sail_failure handle
    (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR m) k)) s msg tr.
Proof.
  induction 1 as [msg next st |T oc next st value st' msg tr Hhandle Hfail IH].
  - constructor.
  - destruct oc; try solve [rewrite reject_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; eassumption.
Qed.

Local Lemma pte_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

(** If the checked PTE read at this level terminates the platform run, the
    actual generated walker does so with the same prefix. In particular the
    failure does not reach the walker's guest [PTW_No_Access] branch. *)
Theorem sail_sv39_rec_pte_abort {State} (handle : effect_handler_on State)
    va table level access priv mxr do_sum s tr :
  (level < 3)%nat ->
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  pte_sail_failure handle
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    s "exit"%string tr ->
  forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
  pte_sail_failure handle
    (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
      table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
    s "exit"%string tr.
Proof.
  intros Hlevel Hextra Hread global acc.
  destruct level as [|[|[|level]]]; try lia.
  all: destruct acc.
  all: cbn [Sail._rec_pt_walk Sail.ptw_start_callback Sail.__id Sail.xlen Sail.pagesize_bits].
  all: do 2 (
    lazymatch goal with
    | |- pte_sail_failure _ (ST.Defs.catch_early_return
        (ST.Defs.bind (ST.Defs.liftR (ST.Defs.assert_exp' ?flag ?msg)) _)) _ _ _ =>
      change flag with true;
      rewrite (pte_assert_true msg), mr_lift_return, mr_bind_return;
      cbn beta iota zeta
    end).
  all: rewrite translate_PTE_addr_s_stage, mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta; repeat rewrite mr_bind_return.
  all: now eapply pte_failure_catch_lift.
Qed.

Corollary sail_sv39_pt_walk_pte_abort {State} (handle : effect_handler_on State)
    va table level access priv mxr do_sum s tr :
  (level < 3)%nat ->
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  pte_sail_failure handle
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    s "exit"%string tr ->
  pte_sail_failure handle (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va))
    access priv mxr do_sum table (Z.of_nat level) false ST.S_Stage tt)
    s "exit"%string tr.
Proof.
  intros Hlevel Hextra Hread. unfold Sail.pt_walk.
  now apply sail_sv39_rec_pte_abort.
Qed.

(** The root PTE RAM abort propagates through the miss branch past the
    TLB lookup and miss event. The miss does not produce a guest translation. *)
Theorem sail_sv39_translate_root_pte_abort {State} (handle : effect_handler_on State)
    va asid vmid table access priv mxr do_sum s s_lookup s_walk t_lookup t_event t_read :
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  sail_run handle (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    s None s_lookup t_lookup ->
  sail_run handle (Sail.generate_event ST.EV_TLB_MISS) s_lookup tt s_walk t_event ->
  pte_sail_failure handle (Sail.read_pte (ST.Physaddr (sail_pte_addr 2 va table)) 8)
    s_walk "exit"%string t_read ->
  pte_sail_failure handle (Sail.translate 39 asid vmid table (va_vpn va)
    access priv mxr do_sum ST.S_Stage tt) s "exit"%string (t_lookup ++ t_event ++ t_read).
Proof.
  intros Hextra Hlookup Hevent Hread.
  unfold Sail.translate.
  eapply pte_run_then_failure; [exact Hlookup |].
  eapply pte_run_then_failure; [exact Hevent |].
  unfold Sail.translate_TLB_miss.
  apply pte_failure_bind.
  exact (sail_sv39_pt_walk_pte_abort handle va table 2 access priv mxr do_sum
    s_walk t_read ltac:(lia) Hextra Hread).
Qed.

Lemma pte_run_lift_then_failure {State A R} (handle : effect_handler_on State)
    (reject_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (k : A -> ST.MR R R) s a sm tm msg failed :
  sail_run handle m s a sm tm ->
  pte_sail_failure handle (ST.Defs.catch_early_return (k a)) sm msg failed ->
  pte_sail_failure handle
    (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR m) k)) s msg (tm ++ failed).
Proof.
  induction 1 as [|T oc next st value st' answer finish tr Hhandle Hrun IH]; intro Hfail.
  - exact Hfail.
  - destruct oc; try solve [rewrite reject_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Lemma pte_run_lift_then_failure2 {State A B R} (handle : effect_handler_on State)
    (reject_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (k : B -> ST.MR R R) s a sm tm msg failed :
  sail_run handle m s a sm tm ->
  pte_sail_failure handle (ST.Defs.catch_early_return (ST.Defs.bind (f a) k)) sm msg failed ->
  pte_sail_failure handle
    (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) k))
    s msg (tm ++ failed).
Proof.
  induction 1 as [|T oc next st value st' answer finish tr Hhandle Hrun IH]; intro Hfail.
  - exact Hfail.
  - destruct oc; try solve [rewrite reject_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Local Lemma s_stage_abort_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Theorem sail_sv39_translate_stage_abort {State} (handle : effect_handler_on State)
    (addr : word64) (validated : mword 39) access priv s asid vmid mxr do_sum table msg
    t_asid t_vmid t_mxr t_sum t_table t_translate :
  @Sail.translate_validate_address 64 addr 39 ST.S_Stage = Values.Ok validated ->
  sail_run handle (Sail.get_asid ST.S_Stage) s asid s t_asid ->
  sail_run handle (Sail.get_vmid ST.S_Stage) s vmid s t_vmid ->
  sail_run handle (Sail.get_mxr ST.S_Stage) s mxr s t_mxr ->
  sail_run handle (Sail.get_sum ST.S_Stage) s do_sum s t_sum ->
  sail_run handle (Sail.xatp_to_ppn ST.S_Stage) s table s t_table ->
  pte_sail_failure handle
    (Sail.translate 39 asid vmid table (@subrange_vec_dec 39 validated 38 12)
      access priv mxr do_sum ST.S_Stage tt) s msg t_translate ->
  pte_sail_failure handle (@Sail.translate_stage 64 39 addr access priv ST.S_Stage)
    s msg (t_asid ++ t_vmid ++ t_mxr ++ t_sum ++ t_table ++ t_translate).
Proof.
  intros Hvalid Hasid Hvmid Hmxr Hsum Htable Htranslate.
  unfold Sail.translate_stage. rewrite Hvalid. cbn beta iota zeta.
  lazymatch goal with
  | |- pte_sail_failure _ (ST.Defs.bind (ST.Defs.assert_exp' ?flag ?msg) _) _ _ _ =>
    change flag with true; rewrite (pte_assert_true msg)
  end.
  rewrite s_stage_abort_bind_return. cbn beta.
  eapply pte_run_then_failure; [exact Hasid | cbn beta].
  eapply pte_run_then_failure; [exact Hvmid | cbn beta].
  eapply pte_run_then_failure; [exact Hmxr | cbn beta].
  eapply pte_run_then_failure; [exact Hsum | cbn beta].
  eapply pte_run_then_failure; [exact Htable | cbn beta].
  now apply pte_failure_bind.
Qed.

Existing Instance ST.Decidable_eq_Privilege.

Local Lemma s_stage_abort_not_virtual vm_priv priv :
  sv39_permission_priv vm_priv priv ->
  (Instances.generic_eq priv ST.VirtualSupervisor || Instances.generic_eq priv ST.VirtualUser)%bool = false.
Proof. intros []; reflexivity. Qed.

Local Lemma s_stage_abort_not_shadow vm_access access :
  sv39_permission_access vm_access access ->
  Sail.is_shadow_stack_access access = ST.returnM false.
Proof. intros []; reflexivity. Qed.

(** At the architectural translation entry point the same terminal
    failure is reached before construction of any exception context. *)
Theorem sail_sv39_translateAddr_abort_from_stage {State} (handle : effect_handler_on State)
    va access priv vm_access vm_priv s msg t_mode t_ukte t_stage :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  sail_run handle (Sail.satp_mode priv) s ST.Sv39 s t_mode ->
  sail_run handle (Sail.is_svukte_qualified access priv ST.Sv39) s false s t_ukte ->
  pte_sail_failure handle
    (Sail.translate_stage 39 (Sail.bits_of_virtaddr va) access priv ST.S_Stage) s msg t_stage ->
  pte_sail_failure handle (Sail.translateAddr va access priv) s msg
    (t_mode ++ t_ukte ++ t_mode ++ t_stage).
Proof.
  intros Hpriv Haccess Hextra Hmode Hukte Hstage.
  assert (Hvs : pte_sail_failure handle (Sail.translate_vs_stage va access priv)
    s msg (t_mode ++ t_stage)).
  { unfold Sail.translate_vs_stage. rewrite (s_stage_abort_not_virtual _ _ Hpriv). cbn iota.
    eapply pte_run_then_failure with (v := (ST.S_Stage, ST.Sv39)); [|exact Hstage].
    replace t_mode with (t_mode ++ []) at 1 by apply app_nil_r.
    eapply sail_run_bind; [exact Hmode | constructor]. }
  unfold Sail.translateAddr. cbn beta zeta.
  rewrite (s_stage_abort_not_virtual _ _ Hpriv). cbn iota.
  eapply pte_run_lift_then_failure; [exact Hextra | exact Hmode |].
  cbn beta.
  rewrite (s_stage_abort_not_shadow _ _ Haccess), mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  unfold ST.Defs.and_boolM at 1.
  eapply pte_run_lift_then_failure2; [exact Hextra | exact Hukte |].
  cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
  now eapply pte_failure_catch_lift.
Qed.
