(** * Successful generated LR virtual-read wrappers *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn LrScEquiv.

Import ListNotations.

(** Lift the successful LR address computation through the generated
    explicit virtual-read wrapper. *)
Theorem sail_vmem_read_explicit_lr_success {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    rs offset width ai va aq rl (data : mword (8 * width))
    state addressed final ta tm :
  sail_run handle
    (Sail.get_transformed_data_addr rs offset
      (ST.LoadReserved (aq, rl, ST.Data)) ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle
    (Sail.vmem_read_addr va width (ST.LoadReserved (aq, rl, ST.Data)) ai
      aq (aq && rl) true)
    addressed (Values.Ok data) final tm ->
  sail_run handle
    (Sail.vmem_read_explicit rs offset width
      (ST.LoadReserved (aq, rl, ST.Data)) ai aq (aq && rl) true)
    state (Values.Ok data) final (ta ++ tm).
Proof.
  intros Haddr Hread. unfold Sail.vmem_read_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm).
  eapply run_lift_then_catch; [exact no_extra | exact Hread | constructor].
Qed.

(** The public generated [vmem_read] wrapper supplies [default_access_info]
    before the explicit address/read sequence. *)
Theorem sail_vmem_read_lr_success {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (rs : ST.regidx) offset width aq rl
    va (data : mword (8 * width)) state info addressed final
    tinfo taddr tread :
  sail_run handle
    (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
    state info state tinfo ->
  sail_run handle
    (Sail.get_transformed_data_addr rs offset
      (ST.LoadReserved (aq, rl, ST.Data)) info width)
    state (ST.Ext_DataAddr_OK va)
    addressed taddr ->
  sail_run handle
    (Sail.vmem_read_addr va width
      (ST.LoadReserved (aq, rl, ST.Data)) info aq (aq && rl) true)
    addressed (Values.Ok data) final tread ->
  sail_run handle
    (Sail.vmem_read rs offset width (ST.LoadReserved (aq, rl, ST.Data))
      aq (aq && rl) true)
    state (Values.Ok data) final (tinfo ++ taddr ++ tread).
Proof.
  intros Hinfo Haddr Hread. unfold Sail.vmem_read.
  eapply sail_run_bind with (tr1 := tinfo) (tr2 := taddr ++ tread).
  - exact Hinfo.
  - cbn beta iota zeta.
    eapply sail_vmem_read_explicit_lr_success;
      [exact no_extra | exact Haddr | exact Hread].
Qed.

(** Connect the generated read wrapper to the generated LOADRES body and its
    destination-register write. For width eight, Sail's sign extension is
    retained explicitly. *)
Theorem sail_execute_LOADRES_w8_from_generated_read {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    aq rl rs1 rd (va : ST.virtaddr)
    (data : mword 64) state info addressed read_state final
    tinfo taddr tread tw :
  Z.leb 8 Sail.xlen_bytes = true ->
  sail_run handle
    (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
    state info state tinfo ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64)
      (ST.LoadReserved (aq, rl, ST.Data)) info 8)
    state (ST.Ext_DataAddr_OK va) addressed taddr ->
  sail_run handle
    (Sail.vmem_read_addr va 8 (ST.LoadReserved (aq, rl, ST.Data)) info
      aq (aq && rl) true)
    addressed (Values.Ok data) read_state tread ->
  sail_run handle
    (Sail.wX_bits (ST.Regidx rd) (Sail.sign_extend' 64 data))
    read_state tt final tw ->
  exists trace, sail_run handle
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) 8 (ST.Regidx rd))
    state Sail.RETIRE_SUCCESS final trace.
Proof.
  intros Hwidth Hinfo Haddr Hread Hwrite.
  pose proof (sail_vmem_read_lr_success handle no_extra (ST.Regidx rs1) (Sail.zeros' 64) 8 aq rl va
    data state info addressed read_state tinfo taddr tread Hinfo Haddr Hread)
    as Hvmem.
  eapply sail_execute_LOADRES_from_mem; [exact Hwidth | exact Hvmem | exact Hwrite].
Qed.
