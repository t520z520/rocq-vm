(** * Generated FSW rejection at a translated aligned SIG platform register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessSetupPmm
  PmpEquiv PCBridge ClockBridge FenceEquiv
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessPointerMask
  ScalarAccessExecuteStore ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessFpLoadExecution FloatEquiv_Freg
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler
  ScalarAccessPmaRangeComposition ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualEntry ScalarAccessExecuteStore SailEarlyReturn IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SailPostlude ScalarAccessBoardMisaProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_aligned_sig_fsw_platform_reserved_fault_body `{FloatOps}
    h sys (pa_in : paddr) imm rs src walk tlb' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := pa_in in
  let value := read_freg h src in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  is_aligned va W4 = true ->
  range_contains sail_sig_base sail_sig_size pa W4 = true ->
  pa = scalar_board_sig_platform_write_pa_focused ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = None ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    R_hart h entry ->
    R_scalar_direct_translation_cache tlb entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
    scalar_pmm_disabled entry eff ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists translated trace,
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp32 imm rs src))
        (entry, mem)
        (Sail.with_excinst_offset
          (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
            scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
            sail_pc translated)) (ST.Virtaddr va))
        (translated, mem) trace /\
      R_hart (set_tlb h tlb') translated /\
      R_scalar_direct_translation_cache tlb' translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 value)
        (walk ++ (if pmp_check (csr_pmp cs) eff pa W4 AccStore
          then [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]
          else [])) (StoreFault ExcStoreAccessFault va [] tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0))
        (walk ++ (if pmp_check (csr_pmp cs) eff pa W4 AccStore
          then [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]
          else [])) sys sys /\
      exists ti ta tw,
      sail_run handle
          (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4
            (scalar_store_payload W4 value) (ST.Store ST.Data) false false false)
          (entry, mem)
          (Values.Err (Sail.with_excinst_offset
            (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
              scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
              sail_pc translated)) (ST.Virtaddr va)))
          (translated, mem) (ti ++ ta ++ tw).
Proof.
  intros board cfg handle cs priv tlb eff va pa value mem Halign Hrange Hpa Hactive Htranslate
    Hallow Hreject Hsingle Hram Hpaging Hsatp Hstatus Hlegal entry Hhart Hcache HS Hpmm Hhartid Hcontrols.
  rewrite Hpa in Htranslate, Hrange, Hallow.
  pose proof (scalar_exact_board_translated_aligned_sig_platform_store_reserved_from_walk
    va value h entry tlb' walk sys) as Hprovider.
  specialize (Hprovider Halign Hactive Htranslate Hram Hsingle Hallow Hreject
    Hhart Hcache Hpaging Hsatp Hcontrols Hhartid Hlegal).
  destruct Hprovider as (translated & ttrans & twrite & _ & Hrelated & Hcache' & Hframe & Hwrite & Hstore & Hroute & _).
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W4 rs imm
    Hhart Hstatus Hregisters HS Hpmm) as (t_info & t_addr & _ & Hinfo & Haddr & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) 4 ai (ST.Virtaddr va)
    (scalar_store_payload W4 value) (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated))
    (entry, mem) (entry, mem) (translated, mem) t_addr twrite Haddr Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4
      (scalar_store_payload W4 value) (ST.Store ST.Data) false false false)
    (entry, mem)
    (Values.Err (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
        sail_pc translated)) (ST.Virtaddr va)))
    (translated, mem) (t_info ++ t_addr ++ twrite)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  unfold eff in Hallow.
  unfold ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.bus,
    ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.bus in Hroute.
  destruct (scalar_exact_board_fp32_execute_from_virtual_write_fault
    h entry translated mem mem rs src imm
    (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
        sail_pc translated)) (ST.Virtaddr va))
    (t_info ++ t_addr ++ twrite) Hhart Hvirtual) as (full_trace & Hexec).
  exists translated, full_trace.
  split; [exact Hexec|].
  split; [exact Hrelated|].
  split; [exact Hcache'|].
  split; [exact Hframe|].
  assert (Hpayload : le_bytes_to_word64 (word_to_le_bytes W4 value) =
      zext64 (scalar_store_payload W4 value)).
  { pose proof (scalar_source_device_w4_store_txn_agrees pa value) as Htxn.
    unfold scalar_source_device_store_txn in Htxn.
    pose proof (f_equal (fun t => match fst t with
      | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
    exact Hdata. }
  split.
  - unfold eff. rewrite Hpa, Hallow, Hpayload. exact Hstore.
  - split.
    + unfold eff. rewrite Hpa, Hallow, Hpayload. exact Hroute.
    + exists t_info, t_addr, twrite. exact Hvirtual.
Qed.
