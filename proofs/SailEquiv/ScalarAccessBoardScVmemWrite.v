(** * Aligned single-fragment generated store-conditional *)
From Stdlib Require Import List ZArith Lia Ring.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemComposition ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

(** A naturally aligned store-conditional uses one physical fragment in
    either paging mode. The supplied translation and reservation path
    determines whether there is an actual write. *)
Theorem sail_vmem_write_addr_aligned_sc {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo) (aq rl : bool)
    (data : mword (8 * width_bytes_Z w)) state state' priv paged first second
    tpriv tpaging ttranslate {outcome : Values.result bool ST.ExecutionResult} :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerStore (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type)
      (width_bytes_Z w) (Sail.bits_of_virtaddr va, data, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.is_aligned_vaddr va (width_bytes_Z w) = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) =
    ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_write_value va (width_bytes_Z w) data (ST.StoreConditional (aq, rl, ST.Data)) ai
      (aq && rl) rl true)
    state outcome state' ttranslate ->
  exists tr,
    sail_run handle
      (Sail.vmem_write_addr va (width_bytes_Z w) data (ST.StoreConditional (aq, rl, ST.Data)) ai
        (aq && rl) rl true)
      state outcome state' tr /\
    tr = (tpriv ++ tpaging ++ ttranslate)%list.
Proof.
  intros Hpriv Hbefore Halign Hsplit Hpaging Hwrite.
  exists ((tpriv ++ tpaging ++ ttranslate)%list). split.
  - unfold Sail.vmem_write_addr.
    replace (Bool.eqb true (Sail.is_store_conditional (ST.StoreConditional (aq, rl, ST.Data))))
      with true by (destruct aq, rl; reflexivity).
    rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs.
    try rewrite ScalarAccessVirtualRead.mr_seq_return_defs.
    eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
    cbn beta iota zeta.
    lazymatch goal with |- context[Sail.match_memory_trigger_before ?p ?t ?g] =>
      lazymatch type of Hbefore with _ = ?response =>
        replace (Sail.match_memory_trigger_before p t g) with response
          by (symmetry; exact Hbefore)
      end
    end.
    rewrite ScalarAccessVirtualRead.mr_lift_return_defs,
      ScalarAccessVirtualRead.mr_bind_return_defs.
    assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
      ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
    assert (Hwidth : (width_bytes_Z w >? 0) = true) by (destruct w; reflexivity).
    rewrite Halign. change (ST.not true) with false.
      cbn beta iota zeta; repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
      rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs,
        ScalarAccessVirtualRead.mr_bind_return_defs.
    all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
    all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
    all: destruct paged; cbn beta iota zeta; change (ST.not true) with false.
    all: try rewrite Bool.andb_false_r.
    all: repeat first
      [rewrite ScalarAccessVirtualRead.mr_bind_return_defs
      | rewrite Hpure | rewrite ScalarAccessVirtualRead.mr_lift_return_defs
      | progress cbn beta iota zeta delta [andb]].
    all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
      Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
    all: change (0 <=? 1) with true; change (0 =? 1) with false;
      cbn beta iota zeta; try rewrite Hwidth; cbn beta iota zeta.
    all: destruct va; cbn [Sail.bits_of_virtaddr] in *;
      try rewrite ScalarAccessVirtualRead.add_addr_zero.
    all: replace (8 * (0 + width_bytes_Z w) - 1) with
      (8 * 1 * width_bytes_Z w - 1) by ring.
    all: replace (8 * 0) with 0 by reflexivity.
    all: rewrite (MemComposition.sail_subrange_full_width w data).
    all: rewrite <- (app_nil_r ttranslate).
    all: eapply run_lift_then_catch3; [exact no_extra | exact Hwrite |].
    all: destruct outcome as [success | error]; cbn beta iota zeta.
    all: try solve [unfold ST.Defs.bind0;
      cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind];
      constructor].
    all: cbn [andb]; rewrite ScalarAccessVirtualRead.mr_bind_return_defs.
    all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
    all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta;
      rewrite Z.sub_diag; change (0 >? 0) with false.
    all: change (1 =? 1) with true; change (1 <=? 1) with true;
      change (1 + 1 <=? 1) with false;
      cbn beta iota zeta; change (0 >? 0) with false; cbn beta iota zeta;
      repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure];
      constructor.
  - reflexivity.
Qed.
