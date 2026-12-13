(** * Store-conditional virtual address setup and architectural retirement *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  LrScEquiv MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_write_sc_success {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset (w : AccessWidth) aq rl va ai (data : mword (8 * width_bytes_Z w))
    state addressed final result ti ta tw :
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let width := width_bytes_Z w in
  sail_run handle (Sail.default_access_info kind) state ai state ti ->
  sail_run handle (Sail.get_transformed_data_addr rs offset kind ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_write_addr va width data kind ai (aq && rl) rl true)
    addressed (Values.Ok result) final tw ->
  sail_run handle (Sail.vmem_write rs offset width data kind (aq && rl) rl true)
    state (Values.Ok result) final (ti ++ ta ++ tw).
Proof.
  intros kind width Hinfo Haddr Hwrite. unfold Sail.vmem_write.
  eapply sail_run_bind; [exact Hinfo |].
  unfold Sail.vmem_write_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tw).
  eapply run_lift_then_catch; [exact no_extra | exact Hwrite | constructor].
Qed.

(** The generated instruction returns zero for a committed store and one for
    a reservation miss. Either retirement clears the reservation. *)
Theorem sail_execute_storecon_w8_from_vmem {S} (handle : effect_handler_on S)
    aq rl rs1 rs2 rd (data : word64) state mem_final written cleared result
    tread tmem twrite tclear :
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) state data state tread ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 data
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    state (Values.Ok result) mem_final tmem ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) (sail_sc_result_value result))
    mem_final tt written twrite ->
  sail_run handle (Sail.cancel_reservation tt) written tt cleared tclear ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      state Sail.RETIRE_SUCCESS cleared trace.
Proof.
  intros Hread Hmem Hwrite Hclear. unfold Sail.execute_STORECON.
  change (Z.leb 8 Sail.xlen_bytes) with true.
  cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
  exists (tread ++ tmem ++ twrite ++ tclear ++ []).
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta.
  lazymatch goal with
  | |- context [Sail.vmem_write _ _ _ ?payload _ _ _ _] =>
      replace payload with data by
        (symmetry; exact (MemComposition.sail_subrange_full_width W8 data))
  end.
  eapply sail_run_bind; [exact Hmem |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  rewrite sail_sc_result_value_eq.
  replace (twrite ++ tclear ++ []) with ((twrite ++ tclear) ++ [])
    by now rewrite app_assoc.
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [exact Hwrite | exact Hclear].
Qed.
