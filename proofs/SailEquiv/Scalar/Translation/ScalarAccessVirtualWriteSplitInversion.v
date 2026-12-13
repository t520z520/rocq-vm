(** * Recover generated split STORE outcomes and the exact fragment traces *)
From Stdlib Require Import List ZArith Lia Program.Equality.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn SailPhysicalBus SailScalarPhysicalBus ScalarAccessVirtualRead
  ScalarAccessVirtualWrite ScalarAccessEarlyReturnInversion.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_split_store_return_inversion {S A} (handle : effect_handler_on S)
    (value result : A) state final trace :
  sail_run handle (ST.returnM value) state result final trace ->
  result = value /\ final = state /\ trace = [].
Proof.
  intro Hrun. dependent destruction Hrun. repeat split.
Qed.

Theorem sail_vmem_write_addr_two_fragments_inversion
    board (va : ST.virtaddr) (w : AccessWidth) ai first
    (data : mword (8 * width_bytes_Z w)) reported state final priv tpriv tpaging actual_trace :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first) in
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
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    state reported final actual_trace ->
  (exists error tlow,
    sail_run handle
      (Sail.translate_and_write_value va first (scalar_virtual_store_piece width data 0 first)
        (ST.Store ST.Data) ai false false false)
      state (Values.Err error) final tlow /\
    reported = Values.Err error /\
    actual_trace = tpriv ++ tpaging ++ tlow) \/
  (exists mid low_commit tlow high_result thigh,
    sail_run handle
      (Sail.translate_and_write_value va first (scalar_virtual_store_piece width data 0 first)
        (ST.Store ST.Data) ai false false false)
      state (Values.Ok low_commit) mid tlow /\
    sail_run handle
      (Sail.translate_and_write_value va_high second (scalar_virtual_store_piece width data first second)
        (ST.Store ST.Data) ai false false false)
      mid high_result final thigh /\
    reported = (match high_result with
      | Values.Ok high_commit => Values.Ok (low_commit && high_commit)%bool
      | Values.Err error => Values.Err error
      end) /\
    actual_trace = tpriv ++ tpaging ++ tlow ++ thigh).
Proof.
  intros handle width second va_high Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hactual.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia).
  assert (Hsecond : (width - first >? 0) = true) by (apply Z.gtb_lt; lia).
  unfold second in Hsplit.
  destruct va. cbn [Sail.bits_of_virtaddr] in *.
  pose proof Hactual as Hrun. unfold Sail.vmem_write_addr in Hrun.
  replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data))) with true in Hrun by reflexivity.
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs in Hrun.
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hrun)
    as (priv_state & priv_value & priv_trace & after_priv & Hpriv_run & Hrun_priv & Htrace_priv).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpriv Hpriv_run)
    as (Hpriv_value & Hpriv_state & Hpriv_trace).
  subst priv_value priv_state priv_trace.
  cbn beta iota zeta in Hrun_priv. cbn [Sail.bits_of_virtaddr] in Hrun_priv.
  lazymatch type of Hrun_priv with context[Sail.match_memory_trigger_before ?p ?t ?g] =>
    lazymatch type of Hbefore with _ = ?response =>
      replace (Sail.match_memory_trigger_before p t g) with response in Hrun_priv
        by (symmetry; exact Hbefore)
    end
  end.
  rewrite ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  destruct (Sail.is_aligned_vaddr (ST.Virtaddr x) width);
    try rewrite Hmisaligned in Hrun_priv;
    change (ST.not true) with false in Hrun_priv;
    change (ST.not false) with true in Hrun_priv;
    cbn beta iota zeta in Hrun_priv;
    repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun_priv;
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  all: cbn beta iota zeta in Hrun_priv; unfold ST.Defs.and_boolM in Hrun_priv.
  all: destruct (scalar_run_lift_then_catch2_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun_priv)
    as (page_state & page_value & page_trace & after_page & Hpage_run & Hrun_page & Htrace_page).
  all: destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpaging Hpage_run)
    as (Hpage_value & Hpage_state & Hpage_trace).
  all: subst page_value page_state page_trace.
  all: cbn beta iota zeta in Hrun_page; rewrite Hsecond in Hrun_page;
    change (ST.not false) with true in Hrun_page.
  all: repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_page |
    rewrite Hpure in Hrun_page | rewrite ScalarAccessVirtualRead.mr_lift_return_defs in Hrun_page |
    progress cbn beta iota zeta delta [andb] in Hrun_page].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing] in Hrun_page.
  all: change (0 <=? 1) with true in Hrun_page; change (0 =? 1) with false in Hrun_page;
    cbn beta iota zeta in Hrun_page; rewrite Hfirst in Hrun_page; cbn beta iota zeta in Hrun_page.
  all: cbn [Sail.bits_of_virtaddr] in Hrun_page;
    try rewrite ScalarAccessVirtualRead.add_addr_zero in Hrun_page.
  all: destruct (scalar_run_lift_then_catch3_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hrun_page)
    as (mid & low_result & tlow & low_tail & Hlow & Hhigh_prefix & Htrace_low).
  all: destruct low_result as [low_commit | err].
  all: tryif
    lazymatch type of Hlow with sail_run _ _ _ (Values.Err _) _ _ => idtac end
    then (
      change (sail_run handle (ST.returnM (@Values.Err bool ST.ExecutionResult err))
        mid reported final low_tail) in Hhigh_prefix;
      destruct (scalar_split_store_return_inversion _ _ _ _ _ _ Hhigh_prefix)
        as (Hreported & Hfinal & Hempty);
      subst final; left; exists err, tlow;
      split; [exact Hlow|]; split; [exact Hreported|];
      now rewrite Htrace_priv, Htrace_page, Htrace_low, Hempty, app_nil_r)
    else idtac.
  all: cbn beta iota zeta in Hhigh_prefix;
    rewrite ScalarAccessVirtualRead.mr_bind_return_defs in Hhigh_prefix.
  all: change (0 + 1) with 1 in Hhigh_prefix; change (Z.abs_nat (0 - 1)) with 1%nat in Hhigh_prefix.
  all: unfold ST.Defs.foreach_ZM_up' at 1 in Hhigh_prefix; cbn beta iota zeta in Hhigh_prefix.
  all: change (1 =? 1) with true in Hhigh_prefix; change (1 <=? 1) with true in Hhigh_prefix;
    change (1 + 1 <=? 1) with false in Hhigh_prefix; cbn beta iota zeta in Hhigh_prefix.
  all: rewrite Hsecond in Hhigh_prefix;
    cbn beta iota zeta in Hhigh_prefix; cbn [Sail.bits_of_virtaddr] in Hhigh_prefix.
  all: destruct (scalar_run_lift_then_catch3_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hhigh_prefix)
    as (write_state & high_result & thigh & high_tail & Hhigh & Hremaining & Htrace_high).
  all: assert (Hdone :
    sail_run handle (ST.returnM (match high_result with
      | Values.Ok high_commit => Values.Ok (low_commit && high_commit)%bool
      | Values.Err error => Values.Err error
      end)) write_state reported final high_tail).
  all: try solve [
    destruct high_result; cbn beta iota zeta in *;
    repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs in Hremaining |
      rewrite Hpure in Hremaining | progress cbn beta iota zeta delta [andb] in Hremaining];
    exact Hremaining].
  all: destruct (scalar_split_store_return_inversion _ _ _ _ _ _ Hdone)
    as (Hreported & Hfinal & Hempty).
  all: subst final; right; exists mid, low_commit, tlow, high_result, thigh.
  all: split; [exact Hlow|]; split; [exact Hhigh|]; split; [exact Hreported|].
  all: now rewrite Htrace_priv, Htrace_page, Htrace_low, Htrace_high, Hempty, app_nil_r.
Qed.

Theorem sail_vmem_write_addr_two_fragments_success_inversion
    board (va : ST.virtaddr) (w : AccessWidth) ai first
    (data : mword (8 * width_bytes_Z w)) state final priv tpriv tpaging actual_trace :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first) in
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
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    state (Values.Ok true) final actual_trace ->
  exists mid tlow thigh,
    sail_run handle
      (Sail.translate_and_write_value va first (scalar_virtual_store_piece width data 0 first)
        (ST.Store ST.Data) ai false false false)
      state (Values.Ok true) mid tlow /\
    sail_run handle
      (Sail.translate_and_write_value va_high second (scalar_virtual_store_piece width data first second)
        (ST.Store ST.Data) ai false false false)
      mid (Values.Ok true) final thigh /\
    actual_trace = tpriv ++ tpaging ++ tlow ++ thigh.
Proof.
  intros handle width second va_high Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hactual.
  destruct (sail_vmem_write_addr_two_fragments_inversion board va w ai first data (Values.Ok true)
    state final priv tpriv tpaging actual_trace Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hactual)
    as [(err & tlow & Hlow & Hreported & Htrace)
      | (mid & low_commit & tlow & high_result & thigh & Hlow & Hhigh & Hreported & Htrace)].
  - discriminate Hreported.
  - destruct high_result as [high_commit | err]; [|discriminate Hreported].
    injection Hreported as Hcommits. symmetry in Hcommits.
    apply Bool.andb_true_iff in Hcommits as [Hlow_commit Hhigh_commit].
    subst low_commit high_commit. exists mid, tlow, thigh.
    exact (conj Hlow (conj Hhigh Htrace)).
Qed.
