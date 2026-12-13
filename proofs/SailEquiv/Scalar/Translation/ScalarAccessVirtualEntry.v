(** * Successful generated address validation and virtual access entry points *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn.

Import ListNotations.

Theorem sail_vmem_read_explicit_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width ai va (data : mword (8 * width)) state addressed final ta tm :
  sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Load ST.Data) ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    addressed (Values.Ok data) final tm ->
  sail_run handle
    (Sail.vmem_read_explicit rs offset width (ST.Load ST.Data) ai false false false)
    state (Values.Ok data) final (ta ++ tm).
Proof.
  intros Haddr Hread. unfold Sail.vmem_read_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm).
  eapply run_lift_then_catch; [exact no_extra | exact Hread | constructor].
Qed.

Theorem sail_vmem_write_explicit_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width ai va (data : mword (8 * width)) state addressed final ta tm :
  sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Store ST.Data) ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    addressed (Values.Ok true) final tm ->
  sail_run handle
    (Sail.vmem_write_explicit rs offset width data (ST.Store ST.Data) ai false false false)
    state (Values.Ok true) final (ta ++ tm).
Proof.
  intros Haddr Hwrite. unfold Sail.vmem_write_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm).
  eapply run_lift_then_catch; [exact no_extra | exact Hwrite | constructor].
Qed.

Theorem sail_vmem_write_explicit_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width ai va (data : mword (8 * width)) outcome state addressed final ta tm :
  sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Store ST.Data) ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    addressed (Values.Err outcome) final tm ->
  sail_run handle
    (Sail.vmem_write_explicit rs offset width data (ST.Store ST.Data) ai false false false)
    state (Values.Err (Sail.with_excinst_offset outcome va)) final (ta ++ tm).
Proof.
  intros Haddr Hwrite. unfold Sail.vmem_write_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm).
  eapply run_lift_then_catch; [exact no_extra | exact Hwrite | constructor].
Qed.

Theorem sail_vmem_read_explicit_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset width ai va outcome state addressed final ta tm :
  sail_run handle (Sail.get_transformed_data_addr rs offset (ST.Load ST.Data) ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    addressed (Values.Err outcome) final tm ->
  sail_run handle
    (Sail.vmem_read_explicit rs offset width (ST.Load ST.Data) ai false false false)
    state (Values.Err (Sail.with_excinst_offset outcome va)) final (ta ++ tm).
Proof.
  intros Haddr Hread. unfold Sail.vmem_read_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm).
  eapply run_lift_then_catch; [exact no_extra | exact Hread | constructor].
Qed.
