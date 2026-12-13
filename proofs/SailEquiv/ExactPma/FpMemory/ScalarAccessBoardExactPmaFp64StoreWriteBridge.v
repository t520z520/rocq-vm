(** * Expose the real C.FSD store write from the FP execute path *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion
  FloatEquiv_Freg SailRunDeterminism ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessVirtualWrite ScalarAccessStoreMacro ScalarAccessVirtualWriteInversion ScalarAccessExecuteStoreInversion ScalarAccessBoardExactPmaStoreSetupInversion
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation
  SatpModePreservation.

Open Scope Z_scope.

(** The actual FP execution macro exposes a [vmem_write_addr] run.  In
    particular this bridge keeps the FPR source read from C.FSD in the path;
    later route proofs can identify its bits with the architectural FP value. *)
Theorem scalar_exact_board_fp64_execute_write_bridge `{FloatOps}
    h body rom ram (rs1 : reg_id) (src : freg_id) (imm : mword 12)
    outcome final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 imm)) in
  R_hart h body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  scalar_pmm_disabled body eff ->
  sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs1 src))
    (body, mem) outcome final trace ->
  (exists stored t_info t_addr t_write,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (body, mem) info (body, mem) t_info /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
        (ST.Store ST.Data) info 8)
      (body, mem) (ST.Ext_DataAddr_OK va) (body, mem) t_addr /\
    sail_run handle
      (Sail.vmem_write_addr va 8
        (scalar_store_payload W8 (read_freg h src)) (ST.Store ST.Data) info false false false)
      (body, mem) (Values.Ok stored) final t_write /\ outcome = Sail.RETIRE_SUCCESS) \/
  (exists error t_virtual,
    sail_run handle (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) 8
      (scalar_store_payload W8 (read_freg h src)) (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) final t_virtual /\ outcome = error).
Proof.
  intros board handle mem eff info va Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  assert (Hno_extra : forall T (error : ST.exception) st,
      handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  destruct (scalar_sail_fp_store_run_inversion handle Hno_extra Fp64 imm rs1 src
      (body, mem) _ final trace Hrun)
    as (value & read_state & result & t_source & t_virtual & Hfread & Hvirtual
      & Houtcome & _).
  destruct (fp_rF_bits_runs reject_effects body src) as (t_expected & Hexpected).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (read_freg h src = sail_fread2 body src) in Hfreg.
  rewrite <- Hfreg in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfread Hexpected_board)
    as (-> & -> & _).
  change (sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) 8
      (scalar_store_payload W8 (read_freg h src)) (ST.Store ST.Data) false false false)
    (body, mem) result final t_virtual) in Hvirtual.
  destruct result as [stored|error].
  - left.
    destruct (sail_vmem_write_success_inversion handle Hno_extra
    (ST.Regidx rs1) (Sail.sign_extend' 64 imm) 8
    (scalar_store_payload W8 (read_freg h src)) (body, mem) final t_virtual
    stored Hvirtual)
    as (actual_info & configured & actual_va & addressed & t_info & t_addr & t_write
      & Hinfo & Haddr & Hwrite & _).
  destruct (sail_exact_board_store_setup_inversion 0x80000000 h body mem W8 rs1 imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & Hconfigured & Hvalue & Haddressed & _).
  subst actual_info configured addressed.
  injection Hvalue as Hva. fold va in Hva. subst actual_va.
  exists stored, t_info, t_addr, t_write.
    repeat split; try assumption.
  - right. exists error, t_virtual. split; [exact Hvirtual|exact Houtcome].
Qed.
