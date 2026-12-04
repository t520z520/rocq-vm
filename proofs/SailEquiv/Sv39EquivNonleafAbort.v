From Stdlib Require Import List String ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivWalkRun Sv39EquivWalkBody
  Sv39EquivPteBusFault Sv39EquivPtwAbort.

Import ListNotations Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma nonleaf_abort_assert_true msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma pte_failure_catch_lift_only {State A} (handle : effect_handler_on State)
    (reject_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) s msg tr :
  pte_sail_failure handle m s msg tr ->
  pte_sail_failure handle (ST.Defs.catch_early_return (ST.Defs.liftR m)) s msg tr.
Proof.
  induction 1 as [msg next st |T oc next st value st' msg tr Hhandle Hfail IH].
  - constructor.
  - destruct oc; try solve [rewrite reject_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; eassumption.
Qed.

Local Ltac follow_abort_nonleaf_read Hextra Hread :=
  cbn [Sail._rec_pt_walk Sail.ptw_start_callback Sail.__id Sail.xlen Sail.pagesize_bits];
  do 2 (
    lazymatch goal with
    | |- pte_sail_failure _ (ST.Defs.catch_early_return
        (ST.Defs.bind (ST.Defs.liftR (ST.Defs.assert_exp' ?flag ?msg)) _)) _ _ _ =>
      change flag with true;
      rewrite (nonleaf_abort_assert_true msg), mr_lift_return, mr_bind_return;
      cbn beta iota zeta
    end);
  rewrite translate_PTE_addr_s_stage, mr_lift_return, mr_bind_return;
  cbn beta iota zeta;
  repeat rewrite mr_bind_return;
  eapply pte_run_lift_then_failure; [exact Hextra | exact Hread |];
  cbn beta iota zeta.

Local Ltac follow_abort_nonleaf_validity pte Hextra Hvalid Hrun :=
  unfold ST.Defs.and_boolM at 1;
  rewrite mr_bind_return;
  cbn beta iota zeta;
  lazymatch goal with
  | |- pte_sail_failure _ (ST.Defs.catch_early_return
      (ST.Defs.bind (if ?test then _ else _) _)) _ _ _ =>
    replace test with false by (symmetry; exact (valid_pte_napot_test pte Hvalid))
  end;
  cbn iota;
  rewrite mr_bind_returnm;
  cbn beta;
  unfold ST.Defs.or_boolM at 1;
  eapply pte_run_lift_then_failure2; [exact Hextra | exact Hrun |];
  cbn beta iota zeta;
  rewrite mr_bind_return;
  cbn beta iota zeta.

(** The generated S-stage walk retains an earlier checked, valid
    nonleaf read and its validation when recursion terminates. *)
Theorem sail_sv39_rec_nonleaf_abort {State} (handle : effect_handler_on State)
    va table level access priv mxr do_sum s pte tr_read tr_validity tr_next :
  (level < 2)%nat ->
  (forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None) ->
  vm_pte_valid pte = true ->
  Sail.pte_is_non_leaf (flags_of pte) = true ->
  sail_run handle
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat (S level)) va table)) 8)
    s (Values.Ok pte) s tr_read ->
  sail_run handle (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage)
    s false s tr_validity ->
  (forall next_global (next_acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
    pte_sail_failure handle
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        (sail_sv39_next_table pte) (Z.of_nat level) next_global
        ST.S_Stage tt (Z.of_nat level) next_acc)
      s "exit"%string tr_next) ->
  forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat (S level))),
    pte_sail_failure handle
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat (S level)) global ST.S_Stage tt (Z.of_nat (S level)) acc)
      s "exit"%string (tr_read ++ tr_validity ++ tr_next).
Proof.
  intros Hlevel Hextra Hvalid Hnonleaf Hread Hvalidity Hnext global acc.
  destruct level as [|[|level]]; [| |lia].
  all: destruct acc; follow_abort_nonleaf_read Hextra Hread.
  all: lazymatch goal with
       | |- context [Z.gtb ?current 0] => change (Z.gtb current 0) with true
       end.
  all: follow_abort_nonleaf_validity pte Hextra Hvalid Hvalidity.
  all: lazymatch goal with
       | |- context [if Sail.pte_is_non_leaf ?flags then _ else _] =>
         replace (Sail.pte_is_non_leaf flags) with true by (symmetry; exact Hnonleaf)
       end.
  all: cbn iota; apply pte_failure_catch_lift_only; [exact Hextra | apply Hnext].
Qed.
