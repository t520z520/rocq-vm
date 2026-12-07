(** * Decompose the actual generated scalar STORE entry *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailEarlyReturn ScalarAccessEarlyReturnInversion
  ScalarAccessExecuteStore ScalarAccessReadRunInversion.

Import ListNotations.
Open Scope Z_scope.

(** An actual STORE execution consists of the architectural source-register
    read followed by its generated virtual write.  The latter's success and
    error branches determine the instruction outcome directly. *)
Theorem sail_execute_store_run_inversion {S} (handle : effect_handler_on S)
    (imm : mword 12) (rs1 rs2 : ST.regidx) w state outcome final trace :
  sail_run handle (Sail.execute_STORE imm rs2 rs1 (width_bytes_Z w))
    state outcome final trace ->
  exists source write_state write_result tread twrite,
    sail_run handle (Sail.rX_bits rs2) state source write_state tread /\
    sail_run handle
      (Sail.vmem_write rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (scalar_store_payload w source) (ST.Store ST.Data) false false false)
      write_state write_result final twrite /\
    match write_result with
    | Values.Ok _ => outcome = Sail.RETIRE_SUCCESS
    | Values.Err error => outcome = error
    end /\
    trace = tread ++ twrite.
Proof.
  intro Hrun.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true)
    by (destruct w; reflexivity).
  unfold Sail.execute_STORE in Hrun. rewrite Hwidth in Hrun.
  cbn [ST.Defs.assert_exp'] in Hrun.
  assert (Hreturn : forall A B (a : A) (k : A -> ST.M B),
    ST.Defs.bind (ST.Defs.returnm (E := ST.exception) a) k = k a) by reflexivity.
  rewrite Hreturn in Hrun. cbn beta iota zeta in Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (write_state & source & tread & rest & Hsource & Hrest & Htrace).
  assert (Hwrite_payload :
    Sail.vmem_write rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) false false false =
    Sail.vmem_write rs1 (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (autocast (T := mword)
        (@subrange_vec_dec 64 source (width_bytes_Z w * 8 - 1) 0))
      (ST.Store ST.Data) false false false) by reflexivity.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrest)
    as (final_write & write_result & twrite & tail & Hwrite & Hdone & Hwrite_trace).
  destruct write_result as [stored|error]; cbn beta iota zeta in Hdone.
  - dependent destruction Hdone.
    exists source, write_state, (Values.Ok stored), tread, twrite.
    split; [exact Hsource|]. split.
    + rewrite Hwrite_payload. exact Hwrite.
    + split; [reflexivity|]. rewrite Hwrite_trace. now rewrite app_nil_r.
  - dependent destruction Hdone.
    exists source, write_state, (Values.Err error), tread, twrite.
    split; [exact Hsource|]. split.
    + rewrite Hwrite_payload. exact Hwrite.
    + split; [reflexivity|]. rewrite Hwrite_trace. now rewrite app_nil_r.
Qed.

(** Successful ordinary generated writes expose both setup phases and the
    actual address-level write, including the VA selected by Sail. *)
Theorem sail_vmem_write_success_inversion {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width (data : mword (8 * width)) state final trace stored :
  sail_run handle
    (Sail.vmem_write rs offset width data (ST.Store ST.Data) false false false)
    state (Values.Ok stored) final trace ->
  exists ai configured va addressed tinfo taddr twrite,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      state ai configured tinfo /\
    sail_run handle
      (Sail.get_transformed_data_addr rs offset (ST.Store ST.Data) ai width)
      configured (ST.Ext_DataAddr_OK va) addressed taddr /\
    sail_run handle
      (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
      addressed (Values.Ok stored) final twrite /\
    trace = tinfo ++ taddr ++ twrite.
Proof.
  unfold Sail.vmem_write. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (configured & ai & tinfo & explicit_trace & Hinfo & Hexplicit & Htrace).
  unfold Sail.vmem_write_explicit in Hexplicit.
  destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hexplicit)
    as (addressed & checked & taddr & rest & Haddr & Hrest & Hexplicit_trace).
  destruct checked as [va|err]; cbn beta iota zeta in Hrest.
  - rewrite mr_bind_return in Hrest.
    destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hrest)
      as (write_state & result & twrite & tail & Hwrite & Hdone & Hwrite_trace).
    destruct result as [written|outcome]; cbn beta iota zeta in Hdone.
    + subst trace explicit_trace rest. dependent destruction Hdone.
      exists ai, configured, va, addressed, tinfo, taddr, twrite.
      split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hwrite|].
      exact (f_equal (app tinfo) (f_equal (app taddr) (app_nil_r twrite))).
    + dependent destruction Hdone.
  - cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind
      ST.Interface.iMon_bind] in Hrest.
    dependent destruction Hrest.
Qed.
