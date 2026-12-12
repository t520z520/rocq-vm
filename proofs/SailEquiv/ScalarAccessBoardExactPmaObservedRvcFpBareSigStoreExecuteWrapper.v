(** * Lift a checked bare SIG write fault into compressed FSD execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStorePmpFaultSchedule
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute ScalarAccessSetupPmm PmpEquiv.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpStoreExecution ScalarAccessExecuteStore.
From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualEntry.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

(** This is the short common wrapper used by the routed store matcher.  The
    caller supplies the access setup and the checked `vmem_write_addr` fault;
    this lemma turns them into the actual Sail `execute` fault. *)
Theorem scalar_exact_board_bare_sig_fsd_execute_from_write_addr_fault
    `{FloatOps} h entry body mem mem_after rs src (imm : bv 12) va fault_va
    t_info t_addr t_write:
  let value := read_freg h src in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv
      (effective_priv (hart_csr h) (hart_priv h) AccStore);
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h entry ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (entry, mem) ai (entry, mem) t_info ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) (ST.Store ST.Data) ai 8)
    (entry, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (entry, mem) t_addr ->
  sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
      (ST.Store ST.Data) ai false false false)
    (entry, mem)
    (Values.Err (ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va,
      sail_pc body))) (body, mem_after) t_write ->
  exists tr,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (entry, mem)
      (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va,
          sail_pc body)) (ST.Virtaddr va))
      (body, mem_after) tr.
Proof.
  intros value ai Hentry Hinfo Haddr Hwrite.
  assert (Hno_extra : forall T (error : ST.exception) st,
      handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  set (error := ST.Trap (ST.register_lookup SailPostlude.sail_priv_reg body,
    scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va,
    sail_pc body)).
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra
    (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
    (scalar_store_payload W8 value) error
    (entry, mem) (entry, mem) (body, mem_after) t_addr t_write Haddr Hwrite)
    as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
      (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
    (body, mem_after) (t_info ++ t_addr ++ t_write)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct (scalar_exact_board_fp64_execute_from_virtual_write_fault
    h entry body mem mem_after rs src imm _ _ Hentry Hvirtual) as (tr & Hexec).
  exists tr. exact Hexec.
Qed.
