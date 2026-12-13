(** * Generated active steps for base floating-point loads and stores *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge ActiveOpImm SailIrqUpdate
  ScalarAccessActiveLoad ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadDecode
  ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_raw_fp_memory_instruction (store : bool) (raw : word32)
    (fmt : FpWidth) : ST.instruction :=
  if store then scalar_sail_fp_store fmt
    (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))
    (bv_extract 15 5 raw) (bv_extract 20 5 raw)
  else scalar_sail_fp_load fmt (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    (bv_extract 7 5 raw).

Theorem scalar_sail_active_raw_fp_memory board h sampled fetched body mem body_mem
    step_no store raw fmt td tf te (outcome : ST.ExecutionResult) :
  let handle := sail_scalar_physical_effects board in
  let ins := scalar_sail_raw_fp_memory_instruction store raw fmt in
  R_hart h fetched ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true) ->
  bv_extract 0 7 raw = Z_to_bv 7 (if store then 0x27 else 0x07) ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  (match outcome with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run handle (Sail.execute ins)
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
    outcome (body, body_mem) te ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute
      (outcome, active_base_instruction_info sampled raw ins false)) (body, body_mem) tr.
Proof.
  intros handle ins Hhart Hfs HF HD Hopcode Hwidth Hlanding Hdispatch Hfetch Hdirect Hexec.
  assert (Hdecode : exists tr, sail_run handle (Sail.ext_decode raw)
    (fetched, mem) ins (fetched, mem) tr).
  { destruct store.
    - apply (scalar_sail_decode_fp_store_on_board board mem h); assumption.
    - apply (scalar_sail_decode_fp_load_on_board board mem h); assumption. }
  destruct Hdecode as (tdecode & Hdecode).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  eapply sail_run_hart_active_scalar_base.
  - intros T e [regs memory]; reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - exact Hdispatch.
  - exact Hreenter.
  - exact Hfetch.
  - exact Hdecode.
  - exact Hlanding.
  - exact Hdirect.
  - exact Hexec.
Qed.
