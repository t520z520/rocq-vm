(** * One- and two-fragment generated virtual scalar writes *)
From Stdlib Require Import List ZArith Lia Ring.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemComposition ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

(** The actual paging query is retained even when the ordinary store
    proceeds as one virtual fragment. The supplied translated write
    performs that entire fragment and may update the handler state. *)
Theorem sail_vmem_write_addr_single_fragment {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    (data : mword (8 * width_bytes_Z w)) state state' priv paged first second
    tpriv tpaging ttranslate {outcome : Values.result bool ST.ExecutionResult} :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerStore (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type)
      (width_bytes_Z w) (Sail.bits_of_virtaddr va, data, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) =
    ST.returnM (first, second) ->
  (paged && (second >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_write_value va (width_bytes_Z w) data (ST.Store ST.Data) ai
      false false false)
    state outcome state' ttranslate ->
  exists tr,
    sail_run handle
      (Sail.vmem_write_addr va (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
      state outcome state' tr /\
    tr = (tpriv ++ tpaging ++ ttranslate)%list.
Proof.
  intros Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hwrite.
  exists ((tpriv ++ tpaging ++ ttranslate)%list). split.
  - unfold Sail.vmem_write_addr.
    replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data)))
      with true by reflexivity.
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
    destruct (Sail.is_aligned_vaddr va (width_bytes_Z w));
      try rewrite Hmisaligned;
      change (ST.not true) with false; change (ST.not false) with true;
      cbn beta iota zeta; repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
      rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs,
        ScalarAccessVirtualRead.mr_bind_return_defs.
    all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
    all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
    all: destruct paged; cbn beta iota zeta in *; change (ST.not false) with true.
    all: try (cbn [andb] in Hsingle; rewrite Bool.andb_true_r, Hsingle).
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

Definition scalar_virtual_store_piece width (data : mword (8 * width)) offset bytes :
    mword (8 * bytes) :=
  autocast (subrange_vec_dec data (8 * (offset + bytes) - 1) (8 * offset)).

(** The high-fragment translation runs against the state left by the low
    fragment. Its success or fault becomes the result of the virtual write. *)
Theorem sail_vmem_write_addr_two_fragments {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo) first
    (data : mword (8 * width_bytes_Z w)) state mid final priv result
    tpriv tpaging tlow thigh :
  let width := width_bytes_Z w in
  let second := width - first in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerStore (@existT Z
      (fun fragment_width => (mword 64 * mword (8 * fragment_width) * Z)%type)
      width (Sail.bits_of_virtaddr va, data, width)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width = ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle
    (Sail.translate_and_write_value va first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    state (Values.Ok true) mid tlow ->
  sail_run handle
    (Sail.translate_and_write_value
      (ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first)) second
      (scalar_virtual_store_piece width data first second) (ST.Store ST.Data) ai false false false)
    mid result final thigh ->
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    state result final (tpriv ++ tpaging ++ tlow ++ thigh).
Proof.
  intros width second Hlength Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh.
  destruct va. cbn [Sail.bits_of_virtaddr] in *.
  unfold Sail.vmem_write_addr.
  replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data))) with true by reflexivity.
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs.
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs.
  eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
  cbn beta iota zeta. cbn [Sail.bits_of_virtaddr]. fold width.
  lazymatch goal with |- context[Sail.match_memory_trigger_before ?p ?t ?g] =>
    lazymatch type of Hbefore with _ = ?response =>
      replace (Sail.match_memory_trigger_before p t g) with response
        by (symmetry; exact Hbefore)
    end
  end.
  rewrite ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia).
  assert (Hsecond : (second >? 0) = true) by (apply Z.gtb_lt; unfold second; lia).
  destruct (Sail.is_aligned_vaddr (ST.Virtaddr x) width);
    try rewrite Hmisaligned;
    change (ST.not true) with false; change (ST.not false) with true;
    cbn beta iota zeta; repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
  all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
  all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
  all: cbn beta iota zeta; rewrite Hsecond; change (ST.not false) with true.
  all: repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure |
    rewrite ScalarAccessVirtualRead.mr_lift_return_defs | progress cbn beta iota zeta delta [andb]].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
  all: change (0 <=? 1) with true; change (0 =? 1) with false;
    cbn beta iota zeta; rewrite Hfirst; cbn beta iota zeta.
  all: cbn [Sail.bits_of_virtaddr]; try rewrite ScalarAccessVirtualRead.add_addr_zero.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hlow |].
  all: cbn beta iota zeta; rewrite ScalarAccessVirtualRead.mr_bind_return_defs.
  all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
  all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta.
  all: change (1 =? 1) with true; change (1 <=? 1) with true;
    change (1 + 1 <=? 1) with false; cbn beta iota zeta.
  all: fold second; rewrite Hsecond; cbn beta iota zeta; cbn [Sail.bits_of_virtaddr].
  all: rewrite <- (app_nil_r thigh).
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hhigh |].
  all: destruct result; cbn beta iota zeta;
    repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure |
      progress cbn beta iota zeta delta [andb]]; constructor.
Qed.
