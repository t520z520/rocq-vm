(** * Replay the low-page CLINT store from its actual first page-table walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ClockBridge PCBridge MemComposition
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude ScalarAccessSourceTranslation Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardRamRoute ScalarAccessBoardExactPmaClintNarrowWindowSource
  RamChunks BoardMmioTrace ScalarAccessFaultAddress ScalarAccessSourceGeometry ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import FenceEquiv
  ScalarAccessBoardClintHartFrame ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessVirtualWrite ScalarAccessTranslateWrite
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailIrqUpdate ClintEquiv_Profile
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStorePhysical
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessDevice
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_store_from_walk
    va pa second (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let piece := scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 0 4 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated written_regs ttrans trace,
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) 4 piece (ST.Store ST.Data)
      ai false false false) (pre, mem) (Values.Ok true) (written_regs, mem) trace /\
    bus_txns_step bus (walk ++ [txn]) sys written /\
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board (walk ++ [txn]) = [txn] /\
    R_hart (set_tlb h tlb') written_regs /\
    R_scalar_direct_translation_cache tlb' written_regs /\
    R_clint_hart_zero (sys_clint written) written_regs /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written_regs = ST.register_lookup r pre).
Proof.
  intros cs priv tlb eff mem ai piece payload txn written Hplan Htranslation Hram Hsingle
    Hwidth Hwindow Haccept Hallow Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccStore tlb va W8 4%nat
    second walk pa tlb' Hplan Htranslation Hwidth Hwindow Haccept) as (_ & _ & Hpa).
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Hid' : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0)
    by (rewrite Hframe by discriminate; exact Hid).
  assert (Hpma' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000)
    by (rewrite Hframe by discriminate; exact Hpma).
  assert (Hclint' : R_clint_hart_zero (sys_clint sys) translated).
  { destruct Hclint. constructor; rewrite Hframe by discriminate; assumption. }
  assert (Halign : Z.rem (bv_unsigned pa) 4 = 0) by now rewrite Hpa.
  assert (Hdecode : sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4)
    by now rewrite Hpa.
  destruct (scalar_exact_board_clint_native_window_store_device_with_frame pa W4 W4
    source sys translated Hwindow Hdecode Hid' Hclint')
    as (written_regs & supplied & tdevice & Hdevice & Hroute & Heffect & Hsingle_txn & Hrelated & _ & Hpostframe).
  rewrite scalar_clint_translated_accepted_low_source_txn in Hroute, Heffect, Hsingle_txn.
  assert (Hstate : supplied = written).
  { eapply ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_route_state;
      eassumption. }
  subst supplied.
  destruct (scalar_exact_board_clint_native_window_checked_store_success pa W4 source
    cs priv sys translated written_regs Hwindow Halign Hid' Hpma' (R_hart_pmp _ _ Htranslated)
    Hlegal Hallow (ex_intro _ tdevice Hdevice)) as (tea & twrite & Hea & Hwrite).
  rewrite <- scalar_clint_translated_accepted_low_word_payload in Hwrite.
  pose proof (sail_translate_and_write_scalar_ram handle va pa 4 piece ai ST.PBMT_PMA tt
    (pre, mem) (translated, mem) (written_regs, mem) ttrans tea twrite
    Htranslate Hea Hwrite) as Hfirst.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore
    walk sys Hsingle Htranslation Hram) as Hwalk.
  assert (Hboard : bus_txns_step bus (walk ++ [txn]) sys written).
  { eapply bus_txns_step_append; [exact Hwalk|]. econstructor; [exact Hroute|constructor]. }
  assert (Hprojection : board_mmio_trace board (walk ++ [txn]) = [txn]).
  { transitivity (board_mmio_trace board [txn]).
    - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
        walk [txn] (sys_ram sys) Htranslation Hram).
    - exact Hsingle_txn. }
  assert (Hwritten_hart : R_hart (set_tlb h tlb') written_regs).
  { eapply R_hart_frame_clint; [exact Htranslated|].
    intros q Htime Hcmp Hmsip. now apply Hpostframe. }
  assert (Hwritten_cache : R_scalar_direct_translation_cache tlb' written_regs).
  { apply (scalar_direct_cache_lookup_frame tlb' translated);
      [apply Hpostframe; discriminate|exact Hdata_cache]. }
  exists translated, written_regs, ttrans, (ttrans ++ tea ++ twrite).
  refine (conj Htranslate (conj Hptw (conj Hfirst
    (conj Hboard (conj Heffect (conj Hprojection (conj Hwritten_hart
    (conj Hwritten_cache (conj Hrelated _))))))))).
  intros r Htlb Hmsip Hcmp Htime. now rewrite Hpostframe, Hframe.
Qed.
