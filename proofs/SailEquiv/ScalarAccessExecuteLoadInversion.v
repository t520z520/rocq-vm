(** * Decompose the actual generated scalar LOAD entry and destination write *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ScalarAccessReadRunInversion ScalarAccessEarlyReturnInversion.

Import ListNotations.

Theorem sail_vmem_read_success_inversion {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width (data : mword (8 * width)) state final trace :
  sail_run handle (Sail.vmem_read rs offset width (ST.Load ST.Data) false false false)
    state (Values.Ok data) final trace ->
  exists ai va configured addressed tinfo taddr tread,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data)) state ai configured tinfo /\
    sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Load ST.Data) ai width)
      configured (ST.Ext_DataAddr_OK va) addressed taddr /\
    sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
      addressed (Values.Ok data) final tread /\
    trace = tinfo ++ taddr ++ tread.
Proof.
  unfold Sail.vmem_read. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (configured & ai & tinfo & explicit_trace & Hinfo & Hexplicit & Htrace).
  unfold Sail.vmem_read_explicit in Hexplicit.
  destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hexplicit)
    as (addressed & checked & taddr & rest & Haddr & Hrest & Hexplicit_trace).
  destruct checked as [va|err]; cbn beta iota zeta in Hrest.
  - rewrite mr_bind_return in Hrest.
    destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hrest)
      as (read_state & result & tread & tail & Hread & Hdone & Hread_trace).
    destruct result as [payload|outcome].
    + subst trace explicit_trace rest. dependent destruction Hdone.
      exists ai, va, configured, addressed, tinfo, taddr, tread.
      split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hread|].
      exact (f_equal (app tinfo) (f_equal (app taddr) (app_nil_r tread))).
    + dependent destruction Hdone.
  - cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind] in Hrest.
    dependent destruction Hrest.
Qed.

Theorem sail_execute_load_run_inversion {S} (handle : effect_handler_on S)
    (imm : mword 12) (rs rd : ST.regidx) is_unsigned w state outcome final trace :
  sail_run handle (Sail.execute_LOAD imm rs rd is_unsigned (width_bytes_Z w))
    state outcome final trace ->
  exists read_state result tread,
    sail_run handle
      (Sail.vmem_read rs (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false) state result read_state tread /\
    match result with
    | Values.Ok payload =>
        exists twrite,
          sail_run handle (Sail.wX_bits rd (Sail.extend_value is_unsigned payload))
            read_state tt final twrite /\
          outcome = Sail.RETIRE_SUCCESS /\ trace = tread ++ twrite
    | Values.Err error =>
        outcome = error /\ final = read_state /\ trace = tread
    end.
Proof.
  intro Hrun.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct w; reflexivity).
  unfold Sail.execute_LOAD in Hrun. rewrite Hwidth in Hrun.
  cbn [ST.Defs.assert_exp'] in Hrun.
  assert (Hreturn : forall A B (a : A) (k : A -> ST.M B),
    ST.Defs.bind (ST.Defs.returnm (E := ST.exception) a) k = k a) by reflexivity.
  rewrite Hreturn in Hrun.
  cbn beta iota zeta in Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (read_state & result & tread & rest & Hread & Hrest & Htrace).
  exists read_state, result, tread. split; [exact Hread|].
  destruct result as [payload|error]; cbn beta iota zeta in Hrest.
  - unfold ST.Defs.bind0 in Hrest.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
      as (written & unit_result & twrite & tail & Hwrite & Hdone & Hwrite_trace).
    destruct unit_result. subst trace rest. dependent destruction Hdone.
    exists twrite. split; [exact Hwrite|]. split; [reflexivity|].
    exact (f_equal (app tread) (app_nil_r twrite)).
  - subst trace. dependent destruction Hrest.
    split; [reflexivity|]. split; [reflexivity|apply app_nil_r].
Qed.
