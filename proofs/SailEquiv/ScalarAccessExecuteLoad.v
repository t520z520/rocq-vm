(** * Compose a successful generated virtual read into RV64I LOAD *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessVirtualEntry BoundaryOutcomeAgreement.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Lemma bind_return_defs {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.Defs.returnm (E := ST.exception) a) k = k a.
Proof. reflexivity. Qed.

(* The virtual read premise includes generated default access-info selection,
   address translation, and the [vmem_read_addr] loop. It is intentionally
   privilege agnostic: callers can establish it from their own translated
   address and trigger/PMA/PMP proof. The final premise is the actual generated
   destination-register write. *)
Theorem sail_execute_load_from_vmem_read {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs rd : ST.regidx) (is_unsigned : bool)
    (w : AccessWidth) (payload : mword (8 * width_bytes_Z w))
    state state' state'' tvmem twrite :
  sail_run handle
    (Sail.vmem_read rs (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    state (Values.Ok payload) state' tvmem ->
  sail_run handle (Sail.wX_bits rd (Sail.extend_value is_unsigned payload))
    state' tt state'' twrite ->
  exists trace,
    sail_run handle
      (Sail.execute_LOAD imm rs rd is_unsigned (width_bytes_Z w))
      state Sail.RETIRE_SUCCESS state'' trace /\
    trace = (tvmem ++ twrite)%list.
Proof.
  intros Hread Hwrite.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true).
  { destruct w; reflexivity. }
  exists (tvmem ++ twrite)%list. split.
  - unfold Sail.execute_LOAD.
    rewrite Hwidth. cbn [ST.Defs.assert_exp'].
    rewrite bind_return_defs. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hread |].
    cbn beta iota zeta.
    unfold ST.Defs.bind0. cbn beta iota zeta.
    rewrite <- app_nil_r.
    eapply sail_run_bind; [exact Hwrite | constructor].
  - reflexivity.
Qed.

(* Expanded form: callers may expose the generated access-info computation
   and the explicit virtual-address wrapper separately. The latter includes
   generated effective-address validation and [vmem_read_addr]. *)
Corollary sail_execute_load_from_access_info {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs rd : ST.regidx) (is_unsigned : bool)
    (w : AccessWidth) (payload : mword (8 * width_bytes_Z w))
    state state' state'' tinfo tvirtual twrite ai :
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    state ai state tinfo ->
  sail_run handle
    (Sail.vmem_read_explicit rs (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    state (Values.Ok payload) state' tvirtual ->
  sail_run handle (Sail.wX_bits rd (Sail.extend_value is_unsigned payload))
    state' tt state'' twrite ->
  exists trace,
    sail_run handle
      (Sail.execute_LOAD imm rs rd is_unsigned (width_bytes_Z w))
      state Sail.RETIRE_SUCCESS state'' trace /\
    trace = (tinfo ++ tvirtual ++ twrite)%list.
Proof.
  intros Hinfo Hvirtual Hwrite.
  assert (Hvmem : sail_run handle
      (Sail.vmem_read rs (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      state (Values.Ok payload) state' (tinfo ++ tvirtual)).
  { unfold Sail.vmem_read. eapply sail_run_bind; eassumption. }
  destruct (sail_execute_load_from_vmem_read handle imm rs rd is_unsigned w
    payload state state' state'' (tinfo ++ tvirtual) twrite Hvmem Hwrite)
    as [trace [Hrun Htrace]].
  exists trace. split; [exact Hrun |].
  rewrite Htrace. now rewrite app_assoc.
Qed.

Theorem sail_execute_load_fault_from_access_info {S}
    (handle : effect_handler_on S)
    (imm : mword 12) (rs rd : ST.regidx) (is_unsigned : bool)
    (w : AccessWidth) outcome state state' tinfo tvirtual ai :
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    state ai state tinfo ->
  sail_run handle
    (Sail.vmem_read_explicit rs (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) state' tvirtual ->
  sail_run handle (Sail.execute_LOAD imm rs rd is_unsigned (width_bytes_Z w))
    state outcome state' (tinfo ++ tvirtual)%list.
Proof.
  intros Hinfo Hvirtual.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct w; reflexivity).
  unfold Sail.execute_LOAD.
  rewrite Hwidth. cbn [ST.Defs.assert_exp'].
  rewrite bind_return_defs. cbn beta iota zeta.
  rewrite <- (app_nil_r (tinfo ++ tvirtual)%list).
  eapply sail_run_bind with (tr1 := (tinfo ++ tvirtual)%list) (tr2 := []%list).
  - unfold Sail.vmem_read. eapply sail_run_bind; eassumption.
  - constructor.
Qed.

Theorem sail_execute_load_trap_from_virtual {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (imm : mword 12) (rs rd : ST.regidx) (is_unsigned : bool)
    (w : AccessWidth) ai va priv ctx pc state addressed final tinfo ta tread :
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    state ai state tinfo ->
  sail_run handle (Sail.get_transformed_data_addr rs (Sail.sign_extend' 64 imm)
      (ST.Load ST.Data) ai (width_bytes_Z w))
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_read_addr va (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    addressed (Values.Err (ST.Trap (priv, ctx, pc))) final tread ->
  exists reported,
    sail_run handle (Sail.execute_LOAD imm rs rd is_unsigned (width_bytes_Z w))
      state (ST.Trap (priv, reported, pc)) final (tinfo ++ ta ++ tread)%list /\
    sail_exception_outcome reported = sail_exception_outcome ctx /\
    ST.Trap (priv, reported, pc) = Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va.
Proof.
  intros Hinfo Haddr Hfault.
  pose proof (sail_vmem_read_explicit_fault handle no_extra _ _ _ _ _ _ _ _ _ _ _ Haddr Hfault) as Hread.
  pose proof (sail_execute_load_fault_from_access_info handle imm rs rd is_unsigned w
    _ state final tinfo (ta ++ tread)%list ai Hinfo Hread) as Hexec.
  cbn [Sail.with_excinst_offset] in Hexec.
  eexists. split; [exact Hexec | split].
  - destruct ctx; reflexivity.
  - reflexivity.
Qed.
