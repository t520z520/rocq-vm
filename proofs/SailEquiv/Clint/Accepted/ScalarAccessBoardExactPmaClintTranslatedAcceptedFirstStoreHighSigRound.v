(** * Two successful translated CLINT word stores from matched fetch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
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
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighSigFromWalk
  ScalarAccessBoardExactPmaClintTranslatedTwoWordStoreRound ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Theorem scalar_exact_board_clint_translated_accepted_first_store_high_sig_from_fetch_dispatch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) len raw decoded result tlb ic fetch_bus fetched tf
    (va pa : paddr) second walk_low walk_high tlb_mid tlb_data :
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
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) len) in
  let value := read_xreg h rs2 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes w value))) in
  let payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes w value)))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let txn_high := (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let data_trace := walk_low ++ txn :: walk_high ++ [txn_high] in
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
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  (forall body_out t_dispatch t_reenter t_exec,
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_dispatch ->
    sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) t_reenter ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      (ST.Retire_Success tt) (body_out, mem) t_exec ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body_out, mem) tr) ->
  exists sys_written final trace,
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
    sys_rom sys_written = sys_rom sys /\
    sys_ram sys_written = ram /\
    scalar_exact_board_timer_effect sys txn written /\
    sys_written = written /\
    board_mmio_trace board (fetch_bus ++ data_trace) = [txn; txn_high] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros w irqs mtime ram mem s_irq sampled cs eff h_read h_body h_final value payload payload_high txn pa_high txn_high written data_trace
    Hboundary Hwait Hnone Hmatch Hdecode_src Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hwalk_low Hwalk_high Hdispatch_run.
  eapply (scalar_exact_board_clint_translated_two_word_store_round_from_data
    sys h s step_no imm rs1 rs2 len raw decoded result tlb ic fetch_bus fetched tf
    va pa pa_high walk_low walk_high tlb_data (fun sys_written => sys_written = written)
    Hboundary Hwait Hnone Hmatch Hdecode_src Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal);
    [|exact Hdispatch_run].
  intros body Hsingle Hbody Hclint Hcache Hcontrols Hid.
  assert (Hpaging : hart_scalar_paging_profile h_read) by exact Hprofile.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_high_sig_from_walks
    h_read sys body va pa second walk_low walk_high tlb_mid tlb_data value
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hwalk_low Hwalk_high
    Hsingle Hbody Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & mid & body_out & ttrans_low & ttrans_high & twrite
      & Htranslation_low & Htranslation_high & Hptw_low & Hptw_high & Hwrite & Hstore & Hdata_bus
      & Heffect_low & Hproject & Hwritten_rel & Hdata_cache & Hclint_written & Hregister_frame).
  exists body_out, written, twrite.
  assert (Heffect_high : written = written) by reflexivity.
  assert (Hsys : written = BuildSysState (sys_harts sys) (sys_rom sys) ram (sys_clint written)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) by reflexivity.
  exact (conj Hwrite (conj Hstore (conj Hdata_bus (conj Heffect_low (conj Heffect_high
    (conj Hproject (conj Hwritten_rel (conj Hdata_cache (conj Hclint_written (conj Hsys Hregister_frame)))))))))).
Qed.

Theorem scalar_exact_board_clint_translated_accepted_first_store_high_sig_from_fetch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf
    (va pa : paddr) second walk_low walk_high tlb_mid tlb_data :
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
  let h_body := set_sbuf (set_icache (set_tlb h tlb_data) ic) [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let value := read_xreg h rs2 in
  let raw := encode_store w imm rs1 rs2 in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes w value))) in
  let payload_high := le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes w value)))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let pa_high := scalar_board_sig_version_write_pa_focused in
  let txn_high := (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  let data_trace := walk_low ++ txn :: walk_high ++ [txn_high] in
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
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk pa_high tlb_data) ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high ram ram ->
  exists sys_written final trace,
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
    sys_rom sys_written = sys_rom sys /\
    sys_ram sys_written = ram /\
    scalar_exact_board_timer_effect sys txn written /\
    sys_written = written /\
    board_mmio_trace board (fetch_bus ++ data_trace) = [txn; txn_high] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (fetch_bus ++ data_trace)) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros w irqs mtime ram mem s_irq sampled cs eff h_read h_body h_final value raw payload payload_high txn pa_high txn_high written data_trace
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal
    Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hwalk_low Hwalk_high.
  eapply (scalar_exact_board_clint_translated_accepted_first_store_high_sig_from_fetch_dispatch
    sys h s step_no imm rs1 rs2 4 raw (decode32 raw) (ST.F_Base raw) tlb ic fetch_bus fetched tf
    va pa second walk_low walk_high tlb_mid tlb_data Hboundary Hwait Hnone Hmatch ltac:(unfold raw; apply vm_decode_store)
    Hcoherent Hva Hstatus Hprofile Hsatp Hpmm0 Hlegal Halign Hactive_paging Hplan Hsource_low Hwidth Hwindow Haccept Hallow
    Hsource_high Hallow_high Hwalk_low Hwalk_high).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct Hmatch as (_ & _ & _ & Hfetch & _).
  destruct (sail_run_hart_active_scalar_store board sampled mem fetched mem body_out mem
    step_no w imm rs1 rs2 false td tre tf texec Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.
