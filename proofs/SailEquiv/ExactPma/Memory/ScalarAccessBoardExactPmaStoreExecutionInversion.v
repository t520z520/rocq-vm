(** * Relate the actual STORE source register and virtual address *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism XRegBridge
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessPmaRangeComposition
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessExecuteStore ScalarAccessExecuteStoreInversion ScalarAccessBoardExactPmaStoreSetupInversion.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_store_execute_inversion ram_size h body mem w rs1 rs2
    (imm : mword 12) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let offset := Sail.sign_extend' 64 imm in
  let va := ST.Virtaddr (bv_add (read_xreg h rs1) (sext64 imm)) in
  let width := width_bytes_Z w in
  let data := scalar_store_payload w (read_xreg h rs2) in
  R_hart h body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  scalar_pmm_disabled body eff ->
  sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) width)
    (body, mem) outcome final trace ->
  (exists stored t_source t_info t_addr t_write t_paging,
    sail_run handle (Sail.rX_bits (ST.Regidx rs2)) (body, mem) (read_xreg h rs2) (body, mem) t_source /\
    sail_run handle (Sail.default_access_info (ST.Store ST.Data)) (body, mem) info (body, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) offset (ST.Store ST.Data) info width)
      (body, mem) (ST.Ext_DataAddr_OK va) (body, mem) t_addr /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (body, mem) (translation_active (hart_csr h) eff) (body, mem) t_paging /\
    sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) info false false false)
      (body, mem) (Values.Ok stored) final t_write /\
    outcome = Sail.RETIRE_SUCCESS /\ trace = t_source ++ t_info ++ t_addr ++ t_write) \/
  (exists error t_source t_virtual,
    sail_run handle (Sail.rX_bits (ST.Regidx rs2)) (body, mem) (read_xreg h rs2) (body, mem) t_source /\
    sail_run handle (Sail.vmem_write (ST.Regidx rs1) offset width data (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) final t_virtual /\
    outcome = error /\ trace = t_source ++ t_virtual).
Proof.
  intros board handle eff info offset va width data Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  destruct (sail_execute_store_run_inversion handle imm (ST.Regidx rs1) (ST.Regidx rs2) w
    (body, mem) outcome final trace Hrun)
    as (source & write_state & result & t_source & t_virtual & Hsource & Hvirtual & Houtcome & Htrace).
  destruct (sail_rX_bits_runs reject_effects body rs2) as [t_expected Hexpected].
  rewrite <- (R_hart_xregs _ _ Hhart rs2) in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hsource Hexpected_board)
    as (-> & -> & _).
  destruct result as [stored|error].
  - left.
    destruct (sail_vmem_write_success_inversion handle ltac:(intros T e [regs ram]; reflexivity)
      (ST.Regidx rs1) offset width data (body, mem) final t_virtual stored Hvirtual)
      as (actual_info & configured & actual_va & addressed & t_info & t_addr & t_write
        & Hinfo & Haddr & Hwrite & Hvirtual_trace).
    destruct (sail_exact_board_store_setup_inversion ram_size h body mem w rs1 imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Hvalue & Haddressed & t_paging & Hpaged).
    subst actual_info configured addressed.
    injection Hvalue as Hva. fold va in Hva. subst actual_va.
    exists stored, t_source, t_info, t_addr, t_write, t_paging.
    split; [exact Hsource|]. split; [exact Hinfo|]. split; [exact Haddr|].
    split; [exact Hpaged|]. split; [exact Hwrite|]. split; [exact Houtcome|].
    exact (eq_trans Htrace (f_equal (app t_source) Hvirtual_trace)).
  - right. exists error, t_source, t_virtual.
    exact (conj Hsource (conj Hvirtual (conj Houtcome Htrace))).
Qed.
