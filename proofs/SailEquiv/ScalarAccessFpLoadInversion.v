(** * Recover the virtual read from generated floating-point load execution *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessReadRunInversion ScalarAccessFpLoadExecution.

Open Scope Z_scope.

Theorem scalar_sail_fp_load_run_inversion {S} (handle : effect_handler_on S)
    fmt (imm : bv 12) (rs : reg_id) (rd : freg_id) state outcome final trace :
  sail_run handle (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
    state outcome final trace ->
  exists accessed result read_trace,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (scalar_fp_mem_width fmt)
        (ST.Load ST.Data) false false false)
      state result accessed read_trace /\
    match result with
    | Ok _ => True
    | Err error => outcome = error /\ final = accessed /\ trace = read_trace
    end.
Proof.
  intro Hrun. destruct fmt.
  all: cbn [scalar_sail_fp_load Sail.execute Sail.execute_LOAD_FP
    scalar_fp_mem_width Sail.xlen_bytes Z.leb ST.Defs.assert_exp'] in Hrun.
  all: destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
    as (asserted & proof_width & assert_trace & body_trace & Hassert & Hbody & Htrace).
  all: cbn [Sail.flen_bytes Z.leb ST.Defs.assert_exp'] in Hassert.
  all: dependent destruction Hassert.
  all: cbn beta iota zeta in Hbody.
  all: destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hbody)
    as (accessed & result & read_trace & tail & Hread & Hrest & Hsplit).
  all: exists accessed, result, read_trace; split; [exact Hread|].
  all: destruct result; [exact I|].
  all: cbn beta iota zeta in Hrest; dependent destruction Hrest.
  all: split; [reflexivity|]; split; [reflexivity|].
  all: simpl; rewrite Hsplit; apply app_nil_r.
Qed.
