(** * Platform SIG split stores retain the prefix write on fault *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessStoreMacro ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaBareDeviceStoreWidth MemComposition
  ScalarAccessSourceTranslation ScalarAccessSourceBoardMacro RamChunks BoardMmioTrace Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedVirtual
  ScalarAccessBoardSigHartFrame SailBoardInputs ClintEquiv_Profile SigEquiv IrqEquivTimerProfile.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessFaultAddress
  ScalarAccessSourceTranslationDeterminism ScalarAccessOrdinaryTrapHandler ScalarAccessAlignedVirtualLoad ClockBridge PCBridge
  ScalarAccessBoardExactPmaClintTranslatedSplitStoreDeviceVirtual
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStoreDevice
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_sig_platform_split_store_from_walk
    va (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let high := bv_add_Z pa 4 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let value := zext64 (scalar_store_payload W4 source) in
  let value_high := le_bytes_to_word64 (skipn 4 (word_to_le_bytes W8 source)) in
  let update := sail_sig_platform_write (sys_sig sys) value in
  let response := match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end in
  let physical_fault := match update with Some _ => high | None => pa end in
  let fault := match update with Some _ => bv_add_Z va 4 | None => va end in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault in
  let suffix := (BusStore pa W4 value, response) ::
    match update with Some _ => [(BusStore high W4 value_high, BusFault)] | None => [] end in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  R_sail_board_devices sys pre ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff high W4 AccStore = true ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg written, context, sail_pc written)))
      (written, mem) trace /\
    R_hart (set_tlb h tlb') written /\
    R_sail_board_devices post written /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r translated) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys post /\
    board_mmio_trace board (walk ++ suffix) =
      (BusStore pa W4 value, response) ::
      match update with Some _ => [(BusStore high W4 (mmio_store_word W4 value_high), BusFault)] | None => [] end.
Proof.
  intros cs priv tlb eff pa high mem ai value value_high update response physical_fault fault context
    suffix post Hdevices Hsupervisor Htranslation Hram Hsingle Hallow Hafter
    Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  assert (Htranslated_supervisor :
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated)) ('b"1") = true).
  { rewrite Hframe by discriminate. exact Hsupervisor. }
  assert (Hsig_pre : R_sail_sig (sys_sig sys) translated).
  { unfold R_sail_sig. rewrite !Hframe by discriminate.
    exact (sail_board_signals_agree _ _ Hdevices). }
  destruct (scalar_exact_board_translated_sig_platform_split_store_device
    source cs priv sys translated Htranslated_id Htranslated_pma (R_hart_pmp _ _ Htranslated)
    Hlegal Hallow Hafter Hsig_pre Htranslated_supervisor)
    as (written & tea & twrite & Hea & Hwrite & Hsig & Hsigframe).
  change (match update with Some sig => R_sail_sig sig written
    | None => written = translated end) in Hsig.
  assert (Hwritten : R_hart (set_tlb h tlb') written).
  { exact (R_hart_frame_sig _ _ _ Htranslated Hsigframe). }
  assert (Hpost : R_sail_board_devices post written).
  { constructor.
    - destruct Hdevices as [[Hmsip Hcmp Htime] _].
      assert (Hclint : sys_clint post = sys_clint sys).
      { unfold post. now destruct update. }
      rewrite Hclint.
      constructor; rewrite Hsigframe by discriminate; rewrite Hframe by discriminate; assumption.
    - unfold post. destruct update.
      + exact Hsig.
      + rewrite Hsig. exact Hsig_pre. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff written
    (scalar_paging_registers_from_hart (set_tlb h tlb') written eff Hwritten Hpaging Hsatp))
    as (tpost & Hpost_page).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Haddress : exists taddr, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr physical_fault))
    (written, mem) fault (written, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hactive.
    - assert (Hfaultaddr : scalar_fault_address va pa physical_fault = fault).
      { unfold physical_fault, fault. destruct update; unfold scalar_fault_address.
        - change (bv_add_Z va 4 = bv_add_Z va 4). reflexivity.
        - now rewrite Z.sub_diag, bv_add_Z_0. }
      rewrite <- Hfaultaddr.
      exists tpost. exact (sail_scalar_fault_address_paged handle ai va pa physical_fault
        (written, mem) tpost Hpost_page).
    - assert (Hsame_address : pa = va).
      { destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
          walk (TransOk pa tlb') [] (TransOk va tlb)
          Htranslation (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hram ltac:(constructor))
          as [_ Hresult].
        now inversion Hresult. }
      assert (Hfaultaddr : physical_fault = fault).
      { unfold physical_fault, fault, high. now rewrite Hsame_address. }
      replace (ST.Physaddr pa) with (ST.Physaddr va) by now rewrite Hsame_address.
      rewrite <- Hfaultaddr.
      exact (sail_bare_load_fragment_fault_address board written mem ai va physical_fault
        tpost Hpost_page). }
  destruct Haddress as (taddr & Haddress).
  pose proof (scalar_translated_sig_aperture_store_single_virtual_range cfg cs priv tlb va walk pa tlb'
    W8 (translation_active cs eff) Htranslation eq_refl) as Hplan.
  destruct (sail_vmem_write_addr_single_fragment_value_fault board pre translated written
    mem mem va pa physical_fault fault W8 source ai (translation_active cs eff) tpage ttrans tea twrite taddr
    Hplan Hgva Hpage Htranslate Hea Hwrite Haddress) as (trace & Hrun).
  exists translated, written, ttrans, trace.
  refine (conj Hptw (conj Htranslated (conj Hdata_cache (conj Hframe (conj Hrun
    (conj Hwritten (conj Hpost (conj Hsigframe _)))))))).
  exact (scalar_exact_board_translated_sig_platform_split_store_source
    va source cs priv tlb tlb' walk sys Htranslation Hram Hsingle Hallow Hafter).
Qed.
