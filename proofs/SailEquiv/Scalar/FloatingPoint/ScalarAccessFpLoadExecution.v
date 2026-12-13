(** * Complete a generated floating-point load after its virtual access *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  FloatEquiv_Freg FloatEquiv_Dirty IrqEquivTimerProfile.

Open Scope Z_scope.

Definition scalar_fp_access_width (fmt : FpWidth) : AccessWidth :=
  match fmt with Fp32 => W4 | Fp64 => W8 end.

Definition scalar_fp_mem_width (fmt : FpWidth) : Z :=
  width_bytes_Z (scalar_fp_access_width fmt).

Definition scalar_sail_fp_load fmt (imm : bv 12) (rs : reg_id) (rd : freg_id) :=
  ST.LOAD_FP (imm, ST.Regidx rs, ST.Fregidx rd, scalar_fp_mem_width fmt).

Theorem scalar_sail_fp_load_success eff s accessed fmt (imm : bv 12) (rs : reg_id) (rd : freg_id) data trace :
  let width := scalar_fp_mem_width fmt in
  let value := @Sail.nan_box (8 * width) 64 data in
  sail_run (with_registers eff)
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width
      (ST.Load ST.Data) false false false)
    s (Ok data) accessed trace ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg accessed) = false ->
  exists full_trace,
    sail_run (with_registers eff) (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      s Sail.RETIRE_SUCCESS (fp_dirty_fd (fp_write_freg accessed rd value)) full_trace.
Proof.
  intros width value Hread Hpriv.
  destruct (fp_wF_bits_runs eff accessed rd value Hpriv) as (write_trace & Hwrite).
  destruct fmt; eexists.
  all: cbn [scalar_sail_fp_load Sail.execute Sail.execute_LOAD_FP].
  all: eapply sail_run_bind; [apply assert_true_run|].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hread|].
  all: cbn beta iota.
  all: eapply fp_sail_run_bind0; [exact Hwrite|constructor].
Qed.

Theorem scalar_sail_fp_load_failure eff s accessed fmt (imm : bv 12) (rs : reg_id) (rd : freg_id) failure trace :
  sail_run (with_registers eff)
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (scalar_fp_mem_width fmt)
      (ST.Load ST.Data) false false false)
    s (Err failure) accessed trace ->
  exists full_trace,
    sail_run (with_registers eff) (Sail.execute (scalar_sail_fp_load fmt imm rs rd))
      s failure accessed full_trace.
Proof.
  intro Hread. destruct fmt; eexists.
  all: cbn [scalar_sail_fp_load Sail.execute Sail.execute_LOAD_FP].
  all: eapply sail_run_bind; [apply assert_true_run|].
  all: cbn beta.
  all: eapply sail_run_bind; [exact Hread|constructor].
Qed.
