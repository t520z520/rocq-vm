(** * One-fragment generated virtual LR read and SC translation faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_translate_and_read_value_fault {S} (handle : effect_handler_on S)
    va width access ai aq rl res ctx
    state translated final outcome translate_trace trap_trace :
  sail_run handle (Sail.translateAddr va access (ST.AccessInfo_eff_privilege ai))
    state (Values.Err (ctx, tt)) translated translate_trace ->
  sail_run handle (Sail.trap ctx) translated outcome final trap_trace ->
  sail_run handle (Sail.translate_and_read_value va width access ai aq rl res)
    state (Values.Err outcome) final (translate_trace ++ trap_trace)%list.
Proof.
  intros Htranslate Htrap. unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta. rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.

Theorem sail_translate_and_write_value_fault {S} (handle : effect_handler_on S)
    va width (value : mword (8 * width)) access ai aq rl res ctx
    state translated final outcome translate_trace trap_trace :
  sail_run handle (Sail.translateAddr va access (ST.AccessInfo_eff_privilege ai))
    state (Values.Err (ctx, tt)) translated translate_trace ->
  sail_run handle (Sail.trap ctx) translated outcome final trap_trace ->
  sail_run handle (Sail.translate_and_write_value va width value access ai aq rl res)
    state (Values.Err outcome) final (translate_trace ++ trap_trace)%list.
Proof.
  intros Htranslate Htrap. unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta. rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.

Theorem sail_vmem_read_addr_reserved_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo) (aq rl : bool)
    state final priv paged first second tpriv tpaging ttranslate fault :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load,
      Sail.bits_of_virtaddr va, width_bytes_Z w)) (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.is_aligned_vaddr va (width_bytes_Z w) = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) =
    ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_read_value va (width_bytes_Z w) (ST.LoadReserved (aq, rl, ST.Data)) ai
      aq (aq && rl) true) state (Values.Err fault) final ttranslate ->
  exists tr,
    sail_run handle
      (Sail.vmem_read_addr va (width_bytes_Z w) (ST.LoadReserved (aq, rl, ST.Data)) ai aq
        (aq && rl) true)
      state (Values.Err fault) final tr /\
    tr = (tpriv ++ tpaging ++ ttranslate)%list.
Proof.
  intros Hpriv Hbefore Halign Hsplit Hpaging Hread.
  (* Both paging branches use the low fragment for the entire access. *)
  exists ((tpriv ++ tpaging ++ ttranslate)%list). split.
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
    all: rewrite <- (app_nil_r ttranslate).
    all: eapply run_lift_then_catch3; [exact no_extra | exact Hread |].
    all: cbn beta iota zeta; unfold ST.Defs.bind0;
      cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind];
      constructor.
  - reflexivity.
Qed.
