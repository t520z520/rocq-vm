(** * Normalize the data and destination runs of an actual exact-board LOAD *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus HartStateEquiv XRegBridge PmpEquiv
  ScalarAccessLoadState ScalarAccessPmaRangeComposition
  ScalarAccessPointerMask ScalarMstatusModePreservation
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessExecuteLoadInversion ScalarAccessBoardExactPmaLoadSetupInversion.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_load_destination_inversion ram_size s mem rd value final trace :
  let handle := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  sail_run handle (Sail.wX_bits (ST.Regidx rd) value) (s, mem) tt final trace ->
  final = (sail_xwrite s rd value, mem) /\
  (forall h, R_hart h s -> R_hart (write_xreg h rd value) (fst final)).
Proof.
  intros handle Hactual.
  destruct (sail_wX_bits_runs reject_effects s rd value) as [expected_trace Hregisters].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    (sail_rva20s64_board_config ram_size) mem _ _ _ _ _ _ Hregisters) as Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
    as (_ & Hfinal & _).
  split; [exact Hfinal|].
  rewrite Hfinal. cbn. intros h Hhart. now apply R_hart_write_xreg.
Qed.

Theorem sail_exact_board_execute_load_inversion ram_size h s mem w rs rd (imm : mword 12)
    is_unsigned outcome final trace :
  let handle := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := ST.Virtaddr (bv_add (read_xreg h rs) (sext64 imm)) in
  let access := ST.Load ST.Data in
  let width := width_bytes_Z w in
  let offset := Sail.sign_extend' 64 imm in
  let vmem := Sail.vmem_read (ST.Regidx rs) offset width access false false false in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) is_unsigned width)
    (s, mem) outcome final trace ->
  (exists (payload : mword (8 * width)) read_regs read_mem t_vmem t_info t_addr t_read t_write t_paging,
    let value := Sail.extend_value is_unsigned payload in
    sail_run handle vmem (s, mem) (Values.Ok payload) (read_regs, read_mem) t_vmem /\
    sail_run handle (Sail.default_access_info access) (s, mem) info (s, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) offset access info width)
      (s, mem) (ST.Ext_DataAddr_OK va) (s, mem) t_addr /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege info))
      (s, mem) (translation_active cs eff) (s, mem) t_paging /\
    sail_run handle (Sail.vmem_read_addr va width access info false false false)
      (s, mem) (Values.Ok payload) (read_regs, read_mem) t_read /\
    sail_run handle (Sail.wX_bits (ST.Regidx rd) value)
      (read_regs, read_mem) tt final t_write /\
    final = (sail_xwrite read_regs rd value, read_mem) /\
    outcome = Sail.RETIRE_SUCCESS /\
    t_vmem = t_info ++ t_addr ++ t_read /\
    trace = t_vmem ++ t_write) \/
  (exists error, sail_run handle vmem (s, mem) (Values.Err error) final trace /\ outcome = error).
Proof.
  intros handle cs eff info va access width offset vmem Hhart Hpaging Hsatp Hstatus Hpmm Hexec.
  destruct (sail_execute_load_run_inversion handle imm (ST.Regidx rs) (ST.Regidx rd)
    is_unsigned w (s, mem) outcome final trace Hexec)
    as ([read_regs read_mem] & [payload | error] & t_vmem & Hvmem & Hend).
  - left.
    destruct Hend as (t_write & Hwrite & Hsuccess & Htrace).
    destruct (sail_vmem_read_success_inversion handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Regidx rs) offset width payload (s, mem) (read_regs, read_mem) t_vmem Hvmem)
      as (actual_info & actual_va & configured & addressed & t_info & t_addr & t_read
        & Hinfo & Haddr & Hread & Hvmem_trace).
    destruct (sail_exact_board_load_setup_inversion ram_size h s mem w rs imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Hvalue & Haddressed & t_paging & Hpaged).
    subst actual_info configured addressed.
    injection Hvalue as Hva. fold va in Hva. subst actual_va.
    pose proof (proj1 (sail_exact_board_load_destination_inversion ram_size read_regs read_mem
      rd (Sail.extend_value is_unsigned payload) final t_write Hwrite)) as Hfinal.
    exists payload, read_regs, read_mem, t_vmem, t_info, t_addr, t_read, t_write, t_paging.
    exact (conj Hvmem (conj Hinfo (conj Haddr (conj Hpaged (conj Hread
      (conj Hwrite (conj Hfinal (conj Hsuccess (conj Hvmem_trace Htrace))))))))).
  - right. destruct Hend as (Houtcome & Hfinal & Htrace).
    exists error. now subst final trace.
Qed.
