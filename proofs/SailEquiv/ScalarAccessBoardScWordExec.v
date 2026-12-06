(** * Store-conditional word execution and architectural retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  LrScEquiv MemComposition SailWordOps.

Import ListNotations.
Open Scope Z_scope.

(** The generated instruction returns zero for a committed store and one for
    a reservation miss. Either retirement clears the reservation. *)
Theorem sail_execute_storecon_w4_from_vmem {S} (handle : effect_handler_on S)
    aq rl rs1 rs2 rd (data : word64) state mem_final written cleared result
    tread tmem twrite tclear :
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) state data state tread ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 4 (bv_extract 0 32 data)
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    state (Values.Ok result) mem_final tmem ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) (sail_sc_result_value result))
    mem_final tt written twrite ->
  sail_run handle (Sail.cancel_reservation tt) written tt cleared tclear ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 4 (ST.Regidx rd))
      state Sail.RETIRE_SUCCESS cleared trace.
Proof.
  intros Hread Hmem Hwrite Hclear. unfold Sail.execute_STORECON.
  change (Z.leb 4 Sail.xlen_bytes) with true.
  cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
  exists (tread ++ tmem ++ twrite ++ tclear ++ []).
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta.
  lazymatch goal with
  | |- context [Sail.vmem_write _ _ _ ?payload _ _ _ _] =>
      replace payload with (bv_extract 0 32 data) by
        (symmetry; rewrite autocast_refl, (sail_low32 64); reflexivity)
  end.
  eapply sail_run_bind; [exact Hmem |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  rewrite sail_sc_result_value_eq.
  replace (twrite ++ tclear ++ []) with ((twrite ++ tclear) ++ [])
    by now rewrite app_assoc.
  eapply sail_run_bind; [|constructor].
  eapply sail_run_bind; [exact Hwrite | exact Hclear].
Qed.
