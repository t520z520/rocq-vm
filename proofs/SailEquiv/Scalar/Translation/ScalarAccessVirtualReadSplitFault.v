(** * A generated split scalar read stops at the first fragment that faults *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn ScalarAccessVirtualRead.

Import ListNotations.

Local Ltac open_split_read_prefix va width first no_extra Hpriv Hbefore Hmisaligned Hsplit Hpaging :=
  destruct va; cbn [Sail.bits_of_virtaddr] in *;
  unfold Sail.vmem_read_addr;
  replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data))) with true by reflexivity;
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs;
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
  eapply run_lift_then_catch; [exact no_extra | exact Hpriv |];
  cbn beta iota zeta; cbn [Sail.bits_of_virtaddr]; fold width;
  rewrite Hbefore, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs;
  let Hpure := fresh "Hpure" in
  let Hfirst := fresh "Hfirst" in
  let Hsecond := fresh "Hsecond" in
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity;
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia);
  assert (Hsecond : (width - first >? 0) = true) by (apply Z.gtb_lt; lia);
  lazymatch goal with |- context[Sail.is_aligned_vaddr ?addr width] =>
    destruct (Sail.is_aligned_vaddr addr width)
  end;
  try rewrite Hmisaligned;
  change (ST.not true) with false; change (ST.not false) with true;
  cbn beta iota zeta; repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
  rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs;
  cbn beta iota zeta; unfold ST.Defs.and_boolM;
  (eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |]);
  cbn beta iota zeta; rewrite Hsecond; change (ST.not false) with true;
  repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure |
    rewrite ScalarAccessVirtualRead.mr_lift_return_defs | progress cbn beta iota zeta delta [andb]];
  cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing];
  change (0 <=? 1) with true; change (0 =? 1) with false;
  cbn beta iota zeta; rewrite Hfirst; cbn beta iota zeta;
  cbn [Sail.bits_of_virtaddr]; try rewrite ScalarAccessVirtualRead.add_addr_zero.

Theorem sail_vmem_read_addr_two_fragments_high_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    first (pa_low : ST.physaddr)
    (low : mword (8 * first))
    state mid final priv outcome tpriv tpaging tlow thigh :
  let width := width_bytes_Z w in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width =
    ST.returnM (first, width - first) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa_low, low)) mid tlow ->
  sail_run handle
    (Sail.translate_and_read_value
      (ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first))
      (width - first) (ST.Load ST.Data) ai false false false)
    mid (Values.Err outcome) final thigh ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final (tpriv ++ tpaging ++ tlow ++ thigh).
Proof.
  intros width Hwidth Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh.
  open_split_read_prefix va width first no_extra Hpriv Hbefore Hmisaligned Hsplit Hpaging.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hlow |].
  all: cbn beta iota zeta; rewrite ScalarAccessVirtualRead.mr_seq_return_defs, mr_bind_return.
  all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
  all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta.
  all: change (1 =? 1) with true; change (1 <=? 1) with true;
    change (1 + 1 <=? 1) with false; cbn beta iota zeta.
  all: replace (width - first >? 0) with true by (symmetry; apply Z.gtb_lt; lia); cbn beta iota zeta.
  all: cbn [Sail.bits_of_virtaddr].
  all: rewrite <- (app_nil_r thigh).
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hhigh |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0;
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind]; constructor.
Qed.

Theorem sail_vmem_read_addr_two_fragments_low_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    first
    state final priv outcome tpriv tpaging tlow :
  let width := width_bytes_Z w in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width =
    ST.returnM (first, width - first) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final tlow ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final (tpriv ++ tpaging ++ tlow).
Proof.
  intros width Hwidth Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow.
  open_split_read_prefix va width first no_extra Hpriv Hbefore Hmisaligned Hsplit Hpaging.
  all: rewrite <- (app_nil_r tlow).
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hlow |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0;
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind]; constructor.
Qed.
