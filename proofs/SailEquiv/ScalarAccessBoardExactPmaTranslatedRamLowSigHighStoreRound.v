(** * Retirement of a translated RAM low store followed by a SIG high store *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedRamLowDeviceHighStoreRound
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreFromWalk.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacro SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessBoardClintCheckedRead ScalarAccessBoardSoftwareMip
  ScalarAccessBoardControls ScalarAccessBoardPostlude ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  ScalarAccessUpdateMip ScalarAccessLoadState ScalarAccessBoardScalarSetup MisaPreservation
  MemComposition RamChunks StoreBuffer ScalarPagingProfilePreservation SatpModePreservation LrScEquiv
  PmpEquiv ScalarAccessPmpScan SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessBoardBareMtimeReadable
  ScalarAccessBoardBareMtimeLoadMacro WfiBoundary ICacheBoundary ScalarAccessLoadRawDecode
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceRamTrace ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardInitialBare
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardClintHartFrame
  ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessVirtualEntry
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessStoreRawDecode EcallEbreakEquiv MachineRegisterEquiv.

From RocqVMProofs.SailEquiv Require Import Sv39EquivWalkBody ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessBridge.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTimerOutcome.

Import ListNotations.
Open Scope Z_scope.


From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreAfterRamFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_translated_ram_low_sig_high_store_from_fetch_dispatch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) len raw decoded result tlb ic fetch_bus fetched tf
    (va pa : paddr) second walk_low walk_high tlb_mid tlb_data :
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let w := W8 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let low_bytes := firstn 4 (word_to_le_bytes w value) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram' := mem_write_bytes ram pa low_bytes in
  let mem' := mkSailPhysicalMemory (sys_rom sys) ram' in
  let written := scalar_source_board_ram sys ram' in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes w value)))) in
  let txn := (BusStore pa_high W4 payload, BusOk (Z_to_bv 64 0)) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) len) in
  let data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn] in
  let trace_bus := fetch_bus ++ data_trace in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk len raw decoded tlb ic) result tlb fetched tf ->
  decoded = Some (I_Store w rs1 rs2 (sext64 imm)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + 4 <= bv_unsigned addr) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram' ram' ->
  (forall body_out t_dispatch t_reenter t_exec,
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_dispatch ->
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) t_reenter ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      (ST.Retire_Success tt) (body_out, mem') t_exec ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body_out, mem') tr) ->
  exists sys_committed final trace,
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_committed ram') in
    sys_rom sys_committed = sys_rom sys /\
    sys_committed = written /\
    board_mmio_trace board trace_bus = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired trace_bus) h_final sys_committed /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem' trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros pa_high w irqs mtime ram mem s_irq sampled cs eff h_read value low_bytes buffer ram' mem'
    written payload txn h_body h_final data_trace trace_bus Hboundary Hwait Hnone Hmatch
    Hdecode Hcoherent Hva Hstatus Hprofile Hsatp Hpmm Hlegal Halign Hactive Hplan
    Htranslate_low Hallow_low Hrange Htranslate_high Hallow_high Hdisjoint Hwalk_low Hwalk_high Hdispatch.
  refine (scalar_exact_board_translated_ram_low_device_high_store_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 len raw decoded result tlb ic fetch_bus fetched tf va pa pa_high
    walk_low walk_high tlb_data (fun committed => committed = written)
    Hboundary Hwait Hnone Hmatch Hdecode Hcoherent Hva Hstatus Hprofile Hsatp Hpmm Hlegal
    Hrange Hdisjoint _ Hdispatch).
  intros body Hsingle Hhart Hclint Hcache Hcontrols Hid.
  destruct (scalar_exact_board_translated_ram_low_sig_high_store_from_walks
    h_read sys body va pa second walk_low walk_high tlb_mid tlb_data value
    Halign Hactive Hplan Htranslate_low Hallow_low Hrange Htranslate_high Hallow_high
    Hwalk_low Hwalk_high Hsingle Hhart Hclint Hcache Hprofile Hsatp Hcontrols Hid Hlegal)
    as (mid & high & ttrans_low & ttrans_high & twrite & Hlow_run & Hhigh_run & Hlow_trace
      & Hhigh_trace & Hwrite & Hstore & Hbus & Hprojection & Hrel & Hhigh_cache & Hhigh_clint & Hframe).
  exists high, written, twrite.
  split; [exact Hwrite|]. split; [exact Hstore|]. split; [exact Hbus|].
  split; [reflexivity|]. split; [exact Hprojection|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hrel|]. split; [exact Hhigh_cache|]. split; [exact Hhigh_clint|].
  intros r Htlb _ _ _. exact (Hframe r Htlb).
Qed.

Theorem scalar_exact_board_translated_ram_low_sig_high_store_from_fetch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf
    (va pa : paddr) second walk_low walk_high tlb_mid tlb_data :
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let w := W8 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let raw := encode_store w imm rs1 rs2 in
  let low_bytes := firstn 4 (word_to_le_bytes w value) in
  let buffer := sbuf_enqueue_bytes_aux pa low_bytes in
  let ram' := mem_write_bytes ram pa low_bytes in
  let mem' := mkSailPhysicalMemory (sys_rom sys) ram' in
  let written := scalar_source_board_ram sys ram' in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes w value)))) in
  let txn := (BusStore pa_high W4 payload, BusOk (Z_to_bv 64 0)) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ [txn] in
  let trace_bus := fetch_bus ++ data_trace in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  va = bv_add (read_xreg h rs1) (sext64 imm) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  (forall addr byte, ic !! addr = Some byte ->
    bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + 4 <= bv_unsigned addr) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram' ram' ->
  exists sys_committed final trace,
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_committed ram') in
    sys_rom sys_committed = sys_rom sys /\
    sys_committed = written /\
    board_mmio_trace board trace_bus = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired trace_bus) h_final sys_committed /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem' trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros pa_high w irqs mtime ram mem s_irq sampled cs eff h_read value raw low_bytes buffer ram' mem' written payload txn h_body h_final data_trace trace_bus
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low
    Hsource_high Hallow_high Hdisjoint Hwalk_low Hwalk_high.
  eapply (scalar_exact_board_translated_ram_low_sig_high_store_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 4 raw (decode32 raw) (ST.F_Base raw) tlb ic fetch_bus fetched tf
    va pa second walk_low walk_high tlb_mid tlb_data Hboundary Hwait Hnone Hmatch ltac:(unfold raw; apply vm_decode_store)
    Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal Halign Hactive_paging Hplan Hsource_low Hallow_low Hrange_low
    Hsource_high Hallow_high Hdisjoint Hwalk_low Hwalk_high).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct Hmatch as (_ & _ & _ & Hfetch & _).
  destruct (sail_run_hart_active_scalar_store board sampled mem fetched mem body_out mem'
    step_no w imm rs1 rs2 false td tre tf texec Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.
