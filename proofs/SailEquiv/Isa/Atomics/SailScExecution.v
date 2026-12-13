From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun LrScEquiv.

Import ListNotations.
Open Scope Z_scope.

Definition sail_sc_truncated (width : Z) (value : word64) : mword (8 * width) :=
  autocast (T := mword) (@subrange_vec_dec 64 value (width * 8 - 1) 0).

Definition sail_sc_memory rs1 width aq rl (value : word64) :=
  Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) width
    (sail_sc_truncated width value) (ST.StoreConditional (aq, rl, ST.Data))
    (aq && rl) rl true.

Local Definition sc_result_program rd (written : result bool ST.ExecutionResult) :=
  match written with
  | Values.Ok b =>
      ST.Defs.bind0
        (ST.Defs.bind0
          (Sail.wX_bits (ST.Regidx rd) (Sail.zero_extend' 64 (Sail.bool_bit_forwards (negb b))))
          (Sail.cancel_reservation tt))
        (ST.returnM Sail.RETIRE_SUCCESS)
  | Values.Err error => ST.returnM error
  end.

Local Lemma execute_storecon_shape aq rl rs1 rs2 width rd :
  Z.leb width Sail.xlen_bytes = true ->
  Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd) =
  ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun value =>
    ST.Defs.bind (sail_sc_memory rs1 width aq rl value) (sc_result_program rd)).
Proof.
  intro Hwidth. unfold Sail.execute_STORECON. rewrite Hwidth.
  cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm]. reflexivity.
Qed.

Theorem sail_execute_sc_after_memory {S} (handle : effect_handler_on S)
    aq rl rs1 rs2 width rd value s s_read s_mem b s_reg s'
    tr_read tr_mem tr_reg tr_cancel :
  Z.leb width Sail.xlen_bytes = true ->
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) s value s_read tr_read ->
  sail_run handle (sail_sc_memory rs1 width aq rl value)
    s_read (Values.Ok b) s_mem tr_mem ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) (sail_sc_result_value b))
    s_mem tt s_reg tr_reg ->
  sail_run handle (Sail.cancel_reservation tt) s_reg tt s' tr_cancel ->
  sail_run handle (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1)
      width (ST.Regidx rd)) s Sail.RETIRE_SUCCESS s'
    (tr_read ++ (tr_mem ++ (tr_reg ++ (tr_cancel ++ []))))%list.
Proof.
  intros Hwidth Hread Hmem Hreg Hcancel.
  rewrite execute_storecon_shape by exact Hwidth.
  eapply sail_run_bind with (v := value) (s1 := s_read); [exact Hread |].
  cbn beta. eapply sail_run_bind with (v := Values.Ok b) (s1 := s_mem).
  - exact Hmem.
  - cbn [sc_result_program]. rewrite sail_sc_result_value_eq.
    unfold ST.Defs.bind0.
    rewrite app_assoc.
    eapply sail_run_bind with (v := tt) (s1 := s'); [|constructor].
    eapply sail_run_bind with (v := tt) (s1 := s_reg); eassumption.
Qed.

Theorem sail_execute_sc_memory_fault {S} (handle : effect_handler_on S)
    aq rl rs1 rs2 width rd value s s_read s_mem trap tr_read tr_mem :
  Z.leb width Sail.xlen_bytes = true ->
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) s value s_read tr_read ->
  sail_run handle (sail_sc_memory rs1 width aq rl value)
    s_read (Values.Err trap) s_mem tr_mem ->
  sail_run handle (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1)
      width (ST.Regidx rd)) s trap s_mem (tr_read ++ (tr_mem ++ []))%list.
Proof.
  intros Hwidth Hread Hmem.
  rewrite execute_storecon_shape by exact Hwidth.
  eapply sail_run_bind with (v := value) (s1 := s_read); [exact Hread |].
  cbn beta. eapply sail_run_bind with (v := Values.Err trap) (s1 := s_mem);
    [exact Hmem | constructor].
Qed.
