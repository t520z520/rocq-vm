(** * Extract the actual singleton virtual STORE write *)
From Stdlib Require Import List ZArith Ring.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessVirtualRead ScalarAccessVirtualWrite
  ScalarAccessEarlyReturnInversion MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_write_addr_single_fragment_inversion
    board (va : ST.virtaddr) (w : AccessWidth) ai
    (data : mword (8 * width_bytes_Z w)) reported state final priv paged first second
    tpriv tpaging actual_trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerStore (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type)
      (width_bytes_Z w) (Sail.bits_of_virtaddr va, data, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) = ST.returnM (first, second) ->
  (paged && (second >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle (Sail.vmem_write_addr va (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
    state reported final actual_trace ->
  exists write_trace,
    sail_run handle
      (Sail.translate_and_write_value va (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
      state reported final write_trace /\
    actual_trace = tpriv ++ tpaging ++ write_trace.
Proof.
  intros handle Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hactual.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  pose proof Hactual as Hrun.
  unfold Sail.vmem_write_addr in Hrun.
  replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data))) with true in Hrun by reflexivity.
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs in Hrun.
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun.
  destruct (scalar_run_lift_then_catch_inversion handle Hno_extra _ _ _ _ _ _ Hrun)
    as (priv_state & priv_value & priv_trace & after_priv & Hpriv_run & Hrun_priv & Htrace_priv).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpriv Hpriv_run) as (Hpriv_value & Hpriv_state & _).
  subst priv_value priv_state.
  cbn beta iota zeta in Hrun_priv.
  lazymatch type of Hrun_priv with context[Sail.match_memory_trigger_before ?p ?t ?g] =>
    lazymatch type of Hbefore with _ = ?response =>
      replace (Sail.match_memory_trigger_before p t g) with response in Hrun_priv
        by (symmetry; exact Hbefore)
    end
  end.
  rewrite ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hwidth : (width_bytes_Z w >? 0) = true) by (destruct w; reflexivity).
  destruct (Sail.is_aligned_vaddr va (width_bytes_Z w));
    try rewrite Hmisaligned in Hrun_priv;
    change (ST.not true) with false in Hrun_priv;
    change (ST.not false) with true in Hrun_priv;
    cbn beta iota zeta in Hrun_priv;
    repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs in Hrun_priv;
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_priv.
  all: cbn beta iota zeta in Hrun_priv; unfold ST.Defs.and_boolM in Hrun_priv.
  all: destruct (scalar_run_lift_then_catch2_inversion handle Hno_extra _ _ _ _ _ _ _ Hrun_priv)
    as (page_state & page_value & page_trace & after_page & Hpage_run & Hrun_page & Htrace_page).
  all: destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hpaging Hpage_run) as (Hpage_value & Hpage_state & _).
  all: subst page_value page_state.
  all: destruct paged; cbn beta iota zeta in Hrun_page; change (ST.not false) with true in Hrun_page.
  all: try (cbn [andb] in Hsingle; rewrite Bool.andb_true_r, Hsingle in Hrun_page).
  all: repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs in Hrun_page | rewrite Hpure in Hrun_page |
    rewrite ScalarAccessVirtualRead.mr_lift_return_defs in Hrun_page |
    progress cbn beta iota zeta delta [andb] in Hrun_page].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing] in Hrun_page.
  all: change (0 <=? 1) with true in Hrun_page; change (0 =? 1) with false in Hrun_page;
    cbn beta iota zeta in Hrun_page; try rewrite Hwidth in Hrun_page; cbn beta iota zeta in Hrun_page.
  all: cbn [Sail.bits_of_virtaddr] in Hrun_page; try rewrite ScalarAccessVirtualRead.add_addr_zero in Hrun_page.
  all: destruct va; cbn [Sail.bits_of_virtaddr] in *; try rewrite ScalarAccessVirtualRead.add_addr_zero in Hrun_page.
  all: replace (8 * (0 + width_bytes_Z w) - 1) with
    (8 * 1 * width_bytes_Z w - 1) in Hrun_page by ring.
  all: replace (8 * 0) with 0 in Hrun_page by reflexivity.
  all: rewrite (MemComposition.sail_subrange_full_width w data) in Hrun_page.
  all: destruct (scalar_run_lift_then_catch3_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hrun_page)
    as (write_state & write_value & write_trace & after_write & Hwrite & Hrest & _).
  all: let paged_value := lazymatch type of Hpaging with
    | sail_run _ _ _ ?is_paged _ _ => is_paged
    end in
    destruct (sail_vmem_write_addr_single_fragment handle Hno_extra (ST.Virtaddr x) w ai
      data state write_state priv paged_value first second tpriv tpaging write_trace
      Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hwrite)
      as (canonical & Hcanonical & Hcanonical_trace).
  all: destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hreported & Hfinal & Htrace).
  all: subst reported final canonical; now exists write_trace.
Qed.
