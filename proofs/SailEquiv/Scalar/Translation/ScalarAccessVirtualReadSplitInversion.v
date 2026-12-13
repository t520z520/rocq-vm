(** * Recover both fragment reads from the actual generated split LOAD *)
From Stdlib Require Import List ZArith Lia Program.Equality.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn SailPhysicalBus SailScalarPhysicalBus ScalarAccessVirtualRead
  ScalarAccessEarlyReturnInversion.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_read_addr_two_fragments_inversion
    board (va : ST.virtaddr) (w : AccessWidth) ai first
    reported state final priv tpriv tpaging actual_trace :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first) in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width = ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  (forall post_priv data,
    Sail.match_memory_trigger_after post_priv
      (ST.TriggerLoadData (@existT Z
        (fun bytes => (mword 64 * mword (8 * bytes) * Z)%type)
        width (Sail.bits_of_virtaddr va, data, width)))
      (Sail.access_is_gva ai) = ST.returnM tt) ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state reported final actual_trace ->
  (exists pa_low (low : mword (8 * first)) pa_high (high : mword (8 * second))
    mid tlow thigh post_priv tpost,
    sail_run handle
      (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
      state (Values.Ok (pa_low, low)) mid tlow /\
    sail_run handle
      (Sail.translate_and_read_value va_high second (ST.Load ST.Data) ai false false false)
      mid (Values.Ok (pa_high, high)) final thigh /\
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) final post_priv final tpost /\
    reported = Values.Ok (scalar_read_join_fragments width first low high) /\
    actual_trace = tpriv ++ tpaging ++ tlow ++ thigh ++ tpost) \/
  (exists error tlow,
    sail_run handle
      (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
      state (Values.Err error) final tlow /\ reported = Values.Err error) \/
  (exists pa_low (low : mword (8 * first)) mid tlow error thigh,
    sail_run handle
      (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
      state (Values.Ok (pa_low, low)) mid tlow /\
    sail_run handle
      (Sail.translate_and_read_value va_high second (ST.Load ST.Data) ai false false false)
      mid (Values.Err error) final thigh /\ reported = Values.Err error).
Proof.
  intros handle width second va_high Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hafter Hactual.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia).
  assert (Hsecond : (width - first >? 0) = true) by (apply Z.gtb_lt; lia).
  unfold second in Hsplit.
  destruct va. cbn [Sail.bits_of_virtaddr] in *.
  pose proof Hactual as Hrun. unfold Sail.vmem_read_addr in Hrun.
  replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data))) with true in Hrun by reflexivity.
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs in Hrun.
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hrun)
    as (priv_state & priv_value & priv_trace & after_priv & Hpriv_run & Hrun_priv & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpriv Hpriv_run)
    as (Hpriv_value & Hpriv_state & _).
  subst priv_value priv_state.
  cbn beta iota zeta in Hrun_priv. cbn [Sail.bits_of_virtaddr] in Hrun_priv.
  rewrite Hbefore, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  destruct (Sail.is_aligned_vaddr (ST.Virtaddr x) width);
    try rewrite Hmisaligned in Hrun_priv;
    change (ST.not true) with false in Hrun_priv;
    change (ST.not false) with true in Hrun_priv;
    cbn beta iota zeta in Hrun_priv;
    repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun_priv;
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  all: cbn beta iota zeta in Hrun_priv; unfold ST.Defs.and_boolM in Hrun_priv.
  all: destruct (scalar_run_lift_then_catch2_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun_priv)
    as (page_state & page_value & page_trace & after_page & Hpage_run & Hrun_page & _).
  all: destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpaging Hpage_run)
    as (Hpage_value & Hpage_state & _).
  all: subst page_value page_state.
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
    as (mid & low_result & tlow & low_tail & Hlow & Hhigh_prefix & _).
  all: destruct low_result as [[pa_low low] | err].
  all: tryif
    lazymatch type of Hlow with sail_run _ _ _ (Values.Err _) _ _ => idtac end
    then (
      cbn beta iota zeta in Hhigh_prefix; unfold ST.Defs.bind0 in Hhigh_prefix;
      cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind] in Hhigh_prefix;
      dependent destruction Hhigh_prefix;
      right; left; exists err, tlow; exact (conj Hlow eq_refl))
    else idtac.
  all: cbn beta iota zeta in Hhigh_prefix;
    rewrite ScalarAccessVirtualRead.mr_seq_return_defs, mr_bind_return in Hhigh_prefix.
  all: change (0 + 1) with 1 in Hhigh_prefix; change (Z.abs_nat (0 - 1)) with 1%nat in Hhigh_prefix.
  all: unfold ST.Defs.foreach_ZM_up' at 1 in Hhigh_prefix; cbn beta iota zeta in Hhigh_prefix.
  all: change (1 =? 1) with true in Hhigh_prefix; change (1 <=? 1) with true in Hhigh_prefix;
    change (1 + 1 <=? 1) with false in Hhigh_prefix; cbn beta iota zeta in Hhigh_prefix.
  all: rewrite Hsecond in Hhigh_prefix;
    cbn beta iota zeta in Hhigh_prefix; cbn [Sail.bits_of_virtaddr] in Hhigh_prefix.
  all: destruct (scalar_run_lift_then_catch3_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hhigh_prefix)
    as (read_state & high_result & thigh & high_tail & Hhigh & Hremaining & _).
  all: destruct high_result as [[pa_high high] | err].
  all: tryif
    lazymatch type of Hhigh with sail_run _ _ _ (Values.Err _) _ _ => idtac end
    then (
      cbn beta iota zeta in Hremaining; unfold ST.Defs.bind0 in Hremaining;
      cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind] in Hremaining;
      dependent destruction Hremaining;
      right; right; exists pa_low, low, mid, tlow, err, thigh;
      exact (conj Hlow (conj Hhigh eq_refl)))
    else idtac.
  all: destruct read_state as [post_regs post_mem].
  all: set (post_priv := ST.register_lookup (ST.R_Privilege ST.cur_privilege) post_regs).
  all: assert (Hpost : exists tpost, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (post_regs, post_mem) post_priv (post_regs, post_mem) tpost)
      by (eexists; econstructor; [reflexivity|constructor]).
  all: destruct Hpost as [tpost Hpost].
  all: pose proof (sail_vmem_read_addr_two_fragments handle Hno_extra (ST.Virtaddr x) w ai
    first pa_low pa_high low high state mid (post_regs, post_mem) priv post_priv
    tpriv tpaging tlow thigh tpost Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh
    Hpost (Hafter post_priv (scalar_read_join_fragments width first low high))) as Hcanonical.
  all: destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hpayload & Hfinal & Htrace).
  all: subst final; left;
    exists pa_low, low, pa_high, high, mid, tlow, thigh, post_priv, tpost;
    exact (conj Hlow (conj Hhigh (conj Hpost (conj Hpayload Htrace)))).
Qed.

Theorem sail_vmem_read_addr_two_fragments_success_inversion
    board (va : ST.virtaddr) (w : AccessWidth) ai first
    (payload : mword (8 * width_bytes_Z w)) state final priv tpriv tpaging actual_trace :
  let handle := sail_scalar_physical_effects board in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first) in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width = ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  (forall post_priv data,
    Sail.match_memory_trigger_after post_priv
      (ST.TriggerLoadData (@existT Z
        (fun bytes => (mword 64 * mword (8 * bytes) * Z)%type)
        width (Sail.bits_of_virtaddr va, data, width)))
      (Sail.access_is_gva ai) = ST.returnM tt) ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state (Values.Ok payload) final actual_trace ->
  exists pa_low (low : mword (8 * first)) pa_high (high : mword (8 * second))
    mid tlow thigh post_priv tpost,
    sail_run handle
      (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
      state (Values.Ok (pa_low, low)) mid tlow /\
    sail_run handle
      (Sail.translate_and_read_value va_high second (ST.Load ST.Data) ai false false false)
      mid (Values.Ok (pa_high, high)) final thigh /\
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) final post_priv final tpost /\
    payload = scalar_read_join_fragments width first low high /\
    actual_trace = tpriv ++ tpaging ++ tlow ++ thigh ++ tpost.
Proof.
  intros handle width second va_high Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hafter Hactual.
  destruct (sail_vmem_read_addr_two_fragments_inversion board va w ai first
    (Values.Ok payload) state final priv tpriv tpaging actual_trace
    Hbounds Hpriv Hbefore Hmisaligned Hsplit Hpaging Hafter Hactual)
    as [(pa_low & low & pa_high & high & mid & tlow & thigh & post_priv & tpost
      & Hlow & Hhigh & Hpost & Hpayload & Htrace)
      | [(err & tlow & _ & Himpossible)
        | (pa_low & low & mid & tlow & err & thigh & _ & _ & Himpossible)]];
    try discriminate Himpossible.
  injection Hpayload as Hpayload.
  exists pa_low, low, pa_high, high, mid, tlow, thigh, post_priv, tpost.
  exact (conj Hlow (conj Hhigh (conj Hpost (conj Hpayload Htrace)))).
Qed.
