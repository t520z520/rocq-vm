(** * Post-state reflection for translated SIG interrupt writes *)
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
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreVirtual
  ScalarAccessBoardExactPmaSigPlatformStoreGenerated SigEquiv IrqEquivTimerProfile.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreFromWalk
  ScalarAccessBoardSigHartFrame SailBoardInputs.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_aligned_sig_platform_store_post_from_walk
    va (source : word64) level h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let txn := (BusStore pa W4 (zext64 (scalar_sig_platform_interrupt_word level)), BusOk (Z_to_bv 64 0)) in
  let sig := mkSailSigState level level level level in
  let post := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig in
  is_aligned va W4 = true ->
  scalar_store_payload W4 source = scalar_sig_platform_interrupt_word level ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  R_hart h pre ->
  R_sail_board_devices sys pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    let written := scalar_sig_platform_set_interrupts level translated in
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    (forall r, r <> sail_tlb_reg ->
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (written, mem) trace /\
    R_sail_board_devices post written /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys post /\
    board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros cs priv tlb eff pa mem ai txn sig post Hva Hword HS Hactive Htranslation Hram
    Hsingle Hallow Hhart Hdevices Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct (scalar_exact_board_translated_aligned_sig_platform_store_from_walk
      va source level h pre tlb' walk sys Hva Hword HS Hactive Htranslation Hram Hsingle
      Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & ttrans & trace & Hptw & Htranslated & Hdata_cache & Hframe &
      Hrun & Hsig & Hsource & Hroute & Hprojection).
  exists translated, ttrans, trace. cbv zeta.
  split; [exact Hptw|].
  split; [exact (scalar_sig_platform_set_interrupts_preserves_hart level _ _ Htranslated)|].
  split; [exact (scalar_sig_platform_set_interrupts_preserves_cache level _ _ Hdata_cache)|].
  split.
  { intros r Htlb Hssip Hmsip Hseip Hmeip.
    rewrite (scalar_sig_platform_set_interrupts_frame level translated r Hssip Hmsip Hseip Hmeip).
    exact (Hframe r Htlb). }
  split; [exact Hrun|].
  split.
  { constructor.
    - destruct Hdevices as [[Hmsip Hcmp Htime] _].
      constructor; rewrite (scalar_sig_platform_set_interrupts_frame level translated) by discriminate;
        rewrite Hframe by discriminate; assumption.
    - exact Hsig. }
  exact (conj Hsource (conj Hroute Hprojection)).
Qed.
