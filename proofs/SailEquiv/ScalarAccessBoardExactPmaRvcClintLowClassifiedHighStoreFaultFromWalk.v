(** Dispatch a classified second W4 fault after an accepted low CLINT W4 store. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  SailIrqUpdate FenceEquiv PCBridge ClockBridge MemComposition ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore
  ScalarAccessVirtualWrite ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPma ScalarAccessSourceTranslation
  Sv39EquivWalkBody ScalarAccessBoardExactPmaClintTranslatedSecondRangeGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStore
  ScalarAccessBoardExactPmaStoreFragmentDenial ScalarAccessBoardSourceTranslationFault
  ScalarAccessSourceRamTrace ScalarAccessBoardRamRoute ScalarAccessSourceBoardMacro
  BoardMmioTrace ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaTimerOutcome
  ClintEquiv_Profile ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreFromWalk
  SailScalarPhysicalBus
  ScalarAccessBoardExactPmaRvcClintLowStoreHighClassification
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighPmaFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighSigPmpFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighRamPmpFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighWordFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedHighRamWordStoreFaultAddress
  ScalarAccessBoardExactPmaTranslatedHighSigGeometry
  SailBridge.
Import ListNotations.
Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_clint_low_classified_high_store_fault_from_walk
    h sys s va pa_low second walk_low walk_high tlb_mid result (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high result ->
  scalar_exact_board_high_store_word_fault cs eff result ->
  bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h s -> R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists fault_va tlb_end exception body trace data_trace,
    scalar_address_exception (match result with TransFault e => e | TransOk _ _ => ExcStoreAccessFault end) exception /\
    fault_va = fst second /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
        ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
      (s, mem sys)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception fault_va, sail_pc body)))
      (body, mem sys) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      data_trace (StoreFault (match result with TransFault e => e | TransOk _ _ => ExcStoreAccessFault end)
        fault_va [] tlb_end) /\
    bus_txns_step bus data_trace sys
      (ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys
        (le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source)))) ) /\
    R_hart (set_tlb h tlb_end) body /\
    R_scalar_direct_translation_cache tlb_end body /\
    R_clint_hart_zero (sys_clint (ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys
        (le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source)))))) body /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r body = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hfault
    Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  set (payload_low := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source)))).
  set (written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written sys payload_low).
  revert Hhigh.
  destruct Hfault as [exc | pa_high tlb_data Hpma | pa_high tlb_data Hsig Hpmp
    | pa_high tlb_data Hclint_high Hreject | pa_high tlb_data fault Hrange Hdenied].
  - intro Hhigh.
    destruct (scalar_exact_board_clint_translated_accepted_first_store_high_fault_from_walks
      h sys s va pa_low second walk_low walk_high tlb_mid exc source
      Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
      as (translated & body & tl & th & tr & exception & Htl & Hth & Hptwl & Hptwh & Hrun & Hkind & Hstore & Hbus & Heffect & Hmmio & Hbody & Hcache' & Hclint' & Hframe).
    exists (fst second), tlb_mid, exception, body, tr,
      (walk_low ++ (BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0)) :: walk_high).
    subst written. eauto 12.
  - intro Hhigh.
      destruct (scalar_exact_board_clint_translated_first_store_high_pma_fault_from_walks
        h sys s va pa_low pa_high second walk_low walk_high tlb_mid tlb_data source
        Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hpma Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & mid & body & tl & th & tr & Htl & Hth & Hptwl & Hptwh & Hrun & Hstore & Hbus & Heffect & Hmmio & Hbody & Hcache' & Hclint' & Hframe).
      exists (fst second), tlb_data, (ST.E_SAMO_Access_Fault tt), body, tr,
        (walk_low ++ (BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0)) :: walk_high).
      subst written. split; [constructor|]. split; [reflexivity|]. eauto 12.
  - intro Hhigh.
      pose proof (scalar_exact_board_translated_high_sig_version_address
        cfg cs tlb_mid priv AccStore va 4 second walk_high pa_high tlb_data
        Hplan Hhigh Hsig) as Hsig_address.
      subst pa_high.
      destruct (scalar_exact_board_clint_translated_first_store_high_sig_pmp_fault_from_walks
        h sys s va pa_low second walk_low walk_high tlb_mid tlb_data source
        Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hpmp Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & mid & high & tl & th & tr & Htl & Hth & Hptwl & Hptwh & Hrun & Hstore & Hbus & Heffect & Hmmio & Hbody & Hcache' & Hclint' & Hframe).
      exists (fst second), tlb_data, (ST.E_SAMO_Access_Fault tt), high, tr,
        (walk_low ++ (BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0)) :: walk_high).
      subst written. split; [constructor|]. split; [reflexivity|]. eauto 12.
  - intro Hhigh.
      set (allowed := pmp_check (csr_pmp cs) eff pa_high W4 AccStore).
      destruct (scalar_exact_board_clint_translated_accepted_first_store_high_word_fault_from_walks
        h sys s va pa_low pa_high second walk_low walk_high tlb_mid tlb_data source
        Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hclint_high Hreject Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & mid & high & tl & th & tr & Htl & Hth & Hptwl & Hptwh & Hrun & Hstore & Hbus & Heffect & Hmmio & Hbody & Hcache' & Hclint' & Hframe).
      exists (fst second), tlb_data, (ST.E_SAMO_Access_Fault tt), high, tr,
        (walk_low ++ (BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0)) :: walk_high ++
          (if allowed then [(BusStore pa_high W4 (le_bytes_to_word64 (firstn 4 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))))), BusFault)] else [])).
      subst written. split; [constructor|]. split; [reflexivity|]. eauto 12.
  - intro Hhigh.
      destruct (scalar_exact_board_clint_translated_first_store_ram_high_pmp_fault_from_walks
        h sys s va pa_low pa_high fault second walk_low walk_high tlb_mid tlb_data source
        Hva Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow Hhigh Hdenied Hrange Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
        as (translated & mid & high & tl & th & tr & Htl & Hth & Hptwl & Hptwh & Hrun & Hstore & Hbus & Heffect & Hmmio & Hbody & Hcache' & Hclint' & Hframe).
      pose proof (scalar_exact_board_translated_high_ram_store_word_fault_address
        cs priv tlb_mid va second walk_high pa_high tlb_data fault Hplan Hhigh Hdenied) as Hfaultaddr.
      exists (fst second), tlb_data,
        (ST.E_SAMO_Access_Fault tt), high, tr,
        (walk_low ++ (BusStore pa_low W4 payload_low, BusOk (Z_to_bv 64 0)) :: walk_high).
      subst written. split; [constructor|]. split; [reflexivity|].
      rewrite Hfaultaddr in Hrun, Hstore. eauto 12.
Qed.
