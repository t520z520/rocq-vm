(** * Lift the actual FP64 virtual-write fault to instruction execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessSetupPmm
  PmpEquiv PCBridge ClockBridge FenceEquiv
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPointerMask
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessFpLoadExecution FloatEquiv_Freg
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler
  ScalarAccessPmaRangeComposition ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFaultFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualEntry ScalarAccessExecuteStore SailEarlyReturn IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SailPostlude ScalarAccessBoardMisaProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp64_execute_from_virtual_write_fault `{FloatOps}
    h entry final mem mem_after rs src (imm : bv 12) error trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let value := read_freg h src in
  R_hart h entry ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
      (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err error) (final, mem_after) trace ->
  exists full_trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (entry, mem) error (final, mem_after) full_trace.
Proof.
  intros board handle value Hhart Hvirtual.
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_read & Hread).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (value = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hfread.
  exists (t_read ++ trace).
  remember Fp64 as fmt eqn:Hfmt. destruct fmt; [discriminate|].
    cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP
      scalar_fp_mem_width scalar_fp_access_width width_bytes_Z Sail.flen_bytes Z.leb].
    eapply sail_run_bind with (tr1 := []).
    - cbv [Sail.flen_bytes scalar_fp_mem_width scalar_fp_access_width width_bytes
        width_bytes_Z Z.of_nat Z.compare Nat.compare Z.leb Pos.compare
        Pos.compare_cont Pos.succ Pos.of_succ_nat ST.Defs.assert_exp'].
      constructor.
    -
    cbn beta. eapply sail_run_bind with (tr1 := t_read); [exact Hfread|].
    cbn beta zeta.
    rewrite <- (app_nil_r trace).
    eapply sail_run_bind with
      (m := Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
        (scalar_fp_mem_width Fp64)
        (TypeCasts.autocast (T := mword)
          (@subrange_vec_dec 64 value (scalar_fp_mem_width Fp64 * 8 - 1) 0))
        (ST.Store ST.Data) false false false)
      (k := fun outcome : result bool ST.ExecutionResult =>
        match outcome with
        | Values.Ok true => ST.returnM Sail.RETIRE_SUCCESS
        | Values.Ok false => Sail.internal_error "extensions/FD/fext_insts.sail" 324
            "store got false from vmem_write"
        | Values.Err error => ST.returnM error
        end)
      (tr1 := trace) (tr2 := []); [exact Hvirtual|constructor].
Qed.
