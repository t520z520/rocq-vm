(** * Actual page-table reads and a state-changing aligned SIG platform store *)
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

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_sig_platform_store_accepted_from_walk
    va (source : word64) sig h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let txn := (BusStore pa W4 (zext64 (scalar_store_payload W4 source)), BusOk (Z_to_bv 64 0)) in
  let post := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig in
  is_aligned va W4 = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 source)) = Some sig ->
  R_sail_board_devices sys pre ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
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
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (written, mem) trace /\
    R_hart (set_tlb h tlb') written /\
    R_sail_board_devices post written /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r translated) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys post /\
    board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros cs priv tlb eff pa mem ai txn post Hva Hword Hdevices Hsupervisor Hactive Htranslation Hram Hsingle
    Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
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
  rewrite Hactive in Hpage.
  assert (Htranslated_supervisor :
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated)) ('b"1") = true).
  { rewrite Hframe by discriminate. exact Hsupervisor. }
  assert (Hsig_pre : R_sail_sig (sys_sig sys) translated).
  { unfold R_sail_sig. rewrite !Hframe by discriminate.
    exact (sail_board_signals_agree _ _ Hdevices). }
  destruct (sail_sig_translated_aligned_platform_store_accepted va source sig cs priv sys pre translated
    ai ttrans tpage Hva Hword Hsig_pre Hallow eq_refl Htranslated_id Htranslated_pma Htranslated_supervisor
    (R_hart_pmp _ _ Htranslated) Hlegal Htranslate Hpage) as (written & trace & Hrun & Hsig & Hsigframe).
  assert (Hpost : R_sail_board_devices post written).
  { constructor.
    - destruct Hdevices as [[Hmsip Hcmp Htime] _].
      constructor; rewrite Hsigframe by discriminate; rewrite Hframe by discriminate; assumption.
    - exact Hsig. }
  pose proof (scalar_exact_board_translated_aligned_sig_platform_store_source va source cs priv tlb tlb'
    walk sys Hva Htranslation Hram Hsingle Hallow) as Hsource.
  cbv zeta in Hsource.
  rewrite Hword in Hsource.
  exists translated, written, ttrans, trace.
  split; [exact Hptw|]. split; [exact Htranslated|]. split; [exact Hdata_cache|].
  split; [exact Hframe|]. split; [exact Hrun|].
  split; [exact (R_hart_frame_sig _ _ _ Htranslated Hsigframe)|].
  exact (conj Hpost (conj Hsigframe Hsource)).
Qed.
