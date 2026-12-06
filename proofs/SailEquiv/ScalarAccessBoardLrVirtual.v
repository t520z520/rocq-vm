(** * One-fragment generated virtual LR read and reservation installation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_read_addr_reserved_single_fragment {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo) (aq rl : bool)
    (pa : ST.physaddr)
    (payload : mword (8 * width_bytes_Z w)) state read_state reserved_state priv post_priv paged first second
    tpriv tpaging ttranslate treserve tpost :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load,
      Sail.bits_of_virtaddr va, width_bytes_Z w)) (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.is_aligned_vaddr va (width_bytes_Z w) = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) =
    ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_read_value va (width_bytes_Z w) (ST.LoadReserved (aq, rl, ST.Data)) ai aq (aq && rl) true)
    state (Values.Ok (pa, payload)) read_state ttranslate ->
  sail_run handle (Sail.load_reservation (Sail.bits_of_physaddr pa) (width_bytes_Z w))
    read_state tt reserved_state treserve ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) reserved_state post_priv reserved_state tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type)
      (width_bytes_Z w) (Sail.bits_of_virtaddr va, payload, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  exists tr,
    sail_run handle (Sail.vmem_read_addr va (width_bytes_Z w) (ST.LoadReserved (aq, rl, ST.Data)) ai aq (aq && rl) true)
      state (Values.Ok payload) reserved_state tr /\
    tr = (tpriv ++ tpaging ++ ttranslate ++ treserve ++ tpost)%list.
Proof.
  intros Hpriv Hbefore Halign Hsplit Hpaging Hread Hreserve Hpost Hafter.
  (* Both paging branches use the low fragment for the entire access. *)
  exists ((tpriv ++ tpaging ++ ttranslate ++ treserve ++ tpost)%list). split.
  - unfold Sail.vmem_read_addr.
    replace (Bool.eqb true (Sail.is_load_reserved (ST.LoadReserved (aq, rl, ST.Data))))
      with true by (vm_compute; reflexivity).
    rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs.
    try rewrite ScalarAccessVirtualRead.mr_seq_return_defs.
    eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
    cbn beta iota zeta.
    rewrite Hbefore, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
    assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
      ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
    assert (Hwidth : (width_bytes_Z w >? 0) = true) by (destruct w; reflexivity).
    rewrite Halign. cbn beta iota zeta. repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs.
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
    cbn beta iota zeta. unfold ST.Defs.and_boolM.
    eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
    destruct paged; cbn beta iota zeta;
      try rewrite Bool.andb_false_r.
    all: repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure | rewrite ScalarAccessVirtualRead.mr_lift_return_defs |
      progress cbn beta iota zeta delta [andb]].
    all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
      Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
    all: change (0 <=? 1) with true; change (0 =? 1) with false;
      cbn beta iota zeta; try rewrite Hwidth; cbn beta iota zeta.
    all: cbn [Sail.bits_of_virtaddr]; try rewrite ScalarAccessVirtualRead.add_addr_zero.
    all: destruct va; cbn [Sail.bits_of_virtaddr] in *; try rewrite ScalarAccessVirtualRead.add_addr_zero.
    all: eapply run_lift_then_catch3; [exact no_extra | exact Hread |].
    all: cbn beta iota zeta; rewrite Z.eqb_refl.
    all: cbn [ST.Defs.assert_exp']; repeat first [rewrite ScalarAccessVirtualRead.mr_lift_return_defs | rewrite ScalarAccessVirtualRead.mr_bind_return_defs].
    all: eapply run_lift_then_catch3; [exact no_extra | exact Hreserve |].
    all: cbn beta iota zeta; rewrite Z.add_0_l, ScalarAccessVirtualRead.sail_update_full_width.
    all: rewrite mr_bind_return.
    all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
    all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta;
      rewrite Z.sub_diag; change (0 >? 0) with false.
    all: change (1 =? 1) with true; change (1 <=? 1) with true;
      change (1 + 1 <=? 1) with false;
      cbn beta iota zeta; change (0 >? 0) with false; cbn beta iota zeta;
      repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure].
    all: rewrite <- (app_nil_r tpost); eapply run_lift_then_catch; [exact no_extra | exact Hpost |].
    all: cbn beta iota zeta.
    all: lazymatch goal with |- context[Sail.match_memory_trigger_after ?p ?t ?g] =>
      replace (Sail.match_memory_trigger_after p t g) with (ST.returnM tt) by (symmetry; exact Hafter)
    end.
    all: rewrite ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_seq_return_defs; constructor.
  - reflexivity.
Qed.
