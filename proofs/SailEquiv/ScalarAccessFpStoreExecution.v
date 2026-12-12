(** * Complete a generated floating-point store after its virtual access *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  HartStateEquiv FloatEquiv_Freg IrqEquivTimerProfile ScalarAccessFpLoadExecution.

Open Scope Z_scope.

Definition scalar_sail_fp_store fmt (imm : bv 12) (rs : reg_id) (src : freg_id) :=
  ST.STORE_FP (imm, ST.Fregidx src, ST.Regidx rs, scalar_fp_mem_width fmt).

Definition scalar_sail_fp_store_data fmt (value : word64) :
    mword (8 * scalar_fp_mem_width fmt) :=
  autocast (T := mword)
    (@subrange_vec_dec 64 value (scalar_fp_mem_width fmt * 8 - 1) 0).

Theorem scalar_sail_fp_store_success eff s accessed fmt (imm : bv 12) (rs : reg_id) (src : freg_id) trace :
  sail_run (with_registers eff)
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (scalar_fp_mem_width fmt)
      (scalar_sail_fp_store_data fmt (sail_fread s src)) (ST.Store ST.Data) false false false)
    s (Ok true) accessed trace ->
  exists full_trace,
    sail_run (with_registers eff) (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      s Sail.RETIRE_SUCCESS accessed full_trace.
Proof.
  intro Hstore.
  destruct (fp_rF_bits_runs eff s src) as (read_trace & Hread).
  destruct fmt; eexists.
  all: cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP].
  all: eapply sail_run_bind; [apply assert_true_run|].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hread|].
  all: cbn beta zeta.
  all: eapply sail_run_bind; [exact Hstore|constructor].
Qed.

Theorem scalar_sail_fp_store_failure eff s accessed fmt (imm : bv 12) (rs : reg_id) (src : freg_id) failure trace :
  sail_run (with_registers eff)
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (scalar_fp_mem_width fmt)
      (scalar_sail_fp_store_data fmt (sail_fread s src)) (ST.Store ST.Data) false false false)
    s (Err failure) accessed trace ->
  exists full_trace,
    sail_run (with_registers eff) (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      s failure accessed full_trace.
Proof.
  intro Hstore.
  destruct (fp_rF_bits_runs eff s src) as (read_trace & Hread).
  destruct fmt; eexists.
  all: cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP].
  all: eapply sail_run_bind; [apply assert_true_run|].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hread|].
  all: cbn beta zeta.
  all: eapply sail_run_bind; [exact Hstore|constructor].
Qed.
