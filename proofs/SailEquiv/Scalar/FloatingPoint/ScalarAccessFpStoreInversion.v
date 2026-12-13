(** * Recover the virtual write and floating register read from STORE_FP *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessReadRunInversion ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_fp_store_run_inversion {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    fmt (imm : bv 12) (rs : reg_id) (src : freg_id) state outcome final trace :
  sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
    state outcome final trace ->
  exists value read_state result read_trace write_trace,
    sail_run handle (Sail.rF_bits (ST.Fregidx src)) state value read_state read_trace /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (scalar_fp_mem_width fmt)
        (scalar_sail_fp_store_data fmt value) (ST.Store ST.Data) false false false)
      read_state result final write_trace /\
    outcome = (match result with Ok _ => Sail.RETIRE_SUCCESS | Err error => error end) /\
    trace = read_trace ++ write_trace.
Proof.
  intro Hrun. destruct fmt.
  all: cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP
    scalar_fp_mem_width Sail.xlen_bytes Z.leb ST.Defs.assert_exp'] in Hrun.
  all: destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (asserted & proof_width & assert_trace & body_trace & Hassert & Hbody & Htrace).
  all: cbn [Sail.flen_bytes Z.leb ST.Defs.assert_exp'] in Hassert.
  all: dependent destruction Hassert.
  all: cbn beta iota zeta in Hbody.
  all: destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hbody)
    as (read_state & value & read_trace & tail & Hread & Hstore & Hsplit).
  all: cbn beta iota zeta in Hstore.
  all: destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hstore)
    as (accessed & result & write_trace & after_write & Hwrite & Hresult & Htail).
  all: destruct result as [[|]|error]; cbn beta iota zeta in Hresult.
  all: try solve [unfold Sail.internal_error, ST.Defs.throw in Hresult;
    dependent destruction Hresult;
    match goal with
    | H : ?handler _ (SI.ExtraOutcome _) _ = Some _ |- _ =>
        rewrite no_extra in H; discriminate H
    end].
  all: dependent destruction Hresult.
  all: eexists value, read_state, _, read_trace, write_trace.
  all: split; [exact Hread|]; split; [exact Hwrite|]; split; [reflexivity|].
  all: now rewrite ?Htrace, ?Hsplit, ?Htail, app_nil_r.
Qed.
