(** * C.FLDSP generated execution reaches its floating-point load failure *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  RvcDecode ScalarAccessFpLoadExecution ScalarAccessRvcFpDoublewordMemoryDecode.

Open Scope Z_scope.

Theorem sail_rvc_fldsp_failure_from_virtual_read eff s accessed (half : word16)
    failure trace :
  sail_run (with_registers eff)
    (Sail.vmem_read (ST.Regidx rvc_x2)
      (@Sail.sign_extend' 12 64
        (bv_zero_extend 12
          (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) ('b"000"))))
      8 (ST.Load ST.Data) false false false)
    s (Err failure) accessed trace ->
  exists full_trace,
    sail_run (with_registers eff)
      (Sail.execute (sail_rvc_fldsp_redirect half))
      s failure accessed full_trace.
Proof.
  intro Hread.
  pose proof (scalar_sail_fp_load_failure eff s accessed Fp64
    (bv_zero_extend 12
      (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) ('b"000")))
    rvc_x2 (bv_extract 7 5 half)
    failure trace Hread) as Hfail.
  exact Hfail.
Qed.

