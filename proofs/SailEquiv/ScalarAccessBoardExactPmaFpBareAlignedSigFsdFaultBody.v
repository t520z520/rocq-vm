(** * Bare aligned compressed FSD to a rejected SIG native access *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessSetupPmm ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessVirtualEntry
  ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardExactPmaCheckedMmioStoreFaultAt
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultMmio
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBareTranslation ScalarAccessFaultAddress ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintTranslatedSplitStoreDeviceVirtual
  ScalarAccessAlignedSource ScalarAccessVirtualWrite ScalarAccessFpStoreExecution
  ScalarAccessPmaRangeComposition ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPma ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ClockBridge PCBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpBareSigStoreExecuteWrapper.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMisaProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition mem_of sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_bare_aligned_sig_fsd_rejected_write_addr
    h sys (imm : bv 12) (rs src : reg_id) entry va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let value := read_freg h src in
  is_aligned va W8 = true ->
  range_contains sail_sig_base sail_sig_size va W8 = true ->
  scalar_sig_native_store_target va W8 = ScalarSigRejected ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va W8 AccStore = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
  scalar_pmm_disabled entry eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  exists tr,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        false false false)
      (entry, mem_of sys)
      (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg entry,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc entry)))
      (entry, mem_of sys) tr.
Proof.
  intros cs priv eff value Halign Hrange Hreject Hbare Hallow Hpaging Hsatp Hstatus
    Hlegal Hentry Hcache HS Hpmm Hhartid Hcontrols.
  set (mem := mem_of sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W8 rs imm
    Hentry Hstatus Hregisters HS Hpmm) as (tinfo & taddr & tpage & Hinfo & Haddr & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (translation_active cs eff) (entry, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Store ST.Data)
    entry mem Hregisters Hbare eq_refl) as (ttrans & Htranslate).
  assert (Hpa_pma : pma_check_range cfg va 8 AccStore false false = Some pma_mmio_attrs).
  { pose proof (scalar_exact_board_sig_store_aperture_pma va W8 Hrange) as Hpma.
    unfold pma_check_access in Hpma. exact Hpma. }
  destruct (scalar_exact_board_translated_aligned_sig_store_rejected_mmio va W8
    (scalar_store_payload W8 value) sys entry Hrange Hreject Hhartid)
    as (tmmio & tread & Hmmio & Hread).
  destruct (scalar_exact_board_checked_mmio_store_fault_at va W8 value cs priv sys entry
    Hpa_pma (ScalarAccessAlignedSource.scalar_aligned_remainder va W8 Halign)
    (ex_intro _ tmmio Hmmio)
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (R_hart_pmp _ _ Hentry) Hlegal Hallow
    (ex_intro _ tread Hread))
    as (tea & twrite & Hea & Hwrite).
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
      (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (entry, mem) ttrans)
    in Htranslate.
  destruct (sail_bare_load_fragment_fault_address board entry mem ai va va tpage Hpage)
    as (texception & Haddress).
  assert (Hranges : scalar_virtual_ranges false va W8 = [(va, width_bytes W8)]).
  { destruct (sail_scalar_virtual_ranges_agree va false W8) as (first & second & Hsplit & Hplan).
    rewrite Hplan. destruct (false && (second >? 0))%bool; cbn; reflexivity. }
  destruct (@sail_vmem_write_addr_single_fragment_value_fault board entry entry entry
    mem mem va va va va W8 value ai false tpage ttrans tea twrite texception
    Hranges ltac:(unfold Sail.access_is_gva, ai; destruct eff; reflexivity)
    Hpage Htranslate Hea Hwrite Haddress) as (trace & Hrun).
  exists trace. exact Hrun.
Qed.

Theorem scalar_exact_board_bare_aligned_sig_fsd_execute_fault
    `{FloatOps} h sys (imm : bv 12) (rs src : reg_id) entry va :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  is_aligned va W8 = true ->
  range_contains sail_sig_base sail_sig_size va W8 = true ->
  scalar_sig_native_store_target va W8 = ScalarSigRejected ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va W8 AccStore = true ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
  scalar_pmm_disabled entry eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  va = bv_add (read_xreg h rs) (sext64 imm) ->
  exists tr,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (entry, mem_of sys)
      (Sail.with_excinst_offset
        (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg entry,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc entry))
        (ST.Virtaddr va))
      (entry, mem_of sys) tr.
Proof.
  intros cs eff Halign Hrange Hreject Hbare Hallow Hpaging Hsatp Hstatus Hlegal
    Hentry Hcache HS Hpmm Hhartid Hcontrols Hva.
  set (mem := mem_of sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W8 rs imm
    Hentry Hstatus Hregisters HS Hpmm) as (tinfo & taddr & _ & Hinfo & Haddr & _).
  subst va.
  destruct (scalar_exact_board_bare_aligned_sig_fsd_rejected_write_addr h sys imm rs src
    entry (read_xreg h rs + sext64 imm)%bv Halign Hrange Hreject Hbare Hallow Hpaging Hsatp Hstatus Hlegal Hentry Hcache
    HS Hpmm Hhartid Hcontrols) as (twrite & Hwrite).
  destruct (scalar_exact_board_bare_sig_fsd_execute_from_write_addr_fault
    h entry entry mem mem rs src imm (read_xreg h rs + sext64 imm)%bv
    (read_xreg h rs + sext64 imm)%bv tinfo taddr twrite Hentry Hinfo Haddr Hwrite)
    as (tr & Hexec).
  exists tr. exact Hexec.
Qed.
