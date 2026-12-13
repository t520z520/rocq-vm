(** * Recover the origin of an actual generated virtual read error *)
From Stdlib Require Import List ZArith Program.Equality.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ScalarAccessReadRunInversion ScalarAccessEarlyReturnInversion.

Import ListNotations.

Theorem sail_vmem_read_error_inversion {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width outcome state final trace :
  sail_run handle (Sail.vmem_read rs offset width (ST.Load ST.Data) false false false)
    state (Values.Err outcome) final trace ->
  exists ai configured t_info,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data)) state ai configured t_info /\
    ((exists error t_addr,
      sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Load ST.Data) ai width)
        configured (ST.Ext_DataAddr_Error error) final t_addr /\
      outcome = ST.Ext_DataAddr_Check_Failure error /\ trace = t_info ++ t_addr) \/
    (exists va addressed error t_addr t_read,
      sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Load ST.Data) ai width)
        configured (ST.Ext_DataAddr_OK va) addressed t_addr /\
      sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
        addressed (Values.Err error) final t_read /\
      outcome = Sail.with_excinst_offset error va /\ trace = t_info ++ t_addr ++ t_read)).
Proof.
  unfold Sail.vmem_read. intro Hrun.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (configured & ai & t_info & t_explicit & Hinfo & Hexplicit & Htrace).
  unfold Sail.vmem_read_explicit in Hexplicit.
  destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hexplicit)
    as (addressed & checked & t_addr & rest & Haddr & Hrest & Hexplicit_trace).
  exists ai, configured, t_info. split; [exact Hinfo|].
  destruct checked as [va|address_error]; cbn beta iota zeta in Hrest.
  - right. rewrite mr_bind_return in Hrest.
    destruct (scalar_run_lift_then_catch_inversion handle no_extra _ _ _ _ _ _ Hrest)
      as (read_state & result & t_read & tail & Hread & Hdone & Hread_trace).
    destruct result as [data|read_error].
    + dependent destruction Hdone.
    + subst trace t_explicit rest. dependent destruction Hdone.
      exists va, addressed, read_error, t_addr, t_read.
      split; [exact Haddr|]. split; [exact Hread|]. split; [reflexivity|].
      exact (f_equal (app t_info) (f_equal (app t_addr) (app_nil_r t_read))).
  - left. subst trace t_explicit.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind] in Hrest.
    dependent destruction Hrest.
    exists address_error, t_addr. split; [exact Haddr|]. split; [reflexivity|].
    exact (f_equal (app t_info) (app_nil_r t_addr)).
Qed.
