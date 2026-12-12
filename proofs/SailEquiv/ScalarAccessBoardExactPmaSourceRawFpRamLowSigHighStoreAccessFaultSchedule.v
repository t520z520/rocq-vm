(** * Raw FP store with a committed RAM fragment and a high SIG fault *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv PCBridge
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaRawFpRoutedWrittenRamFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativeDeviceFaultFromWalkWidth
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNonstandardFaultFromWalkWidth
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativePmpFaultFromWalkWidth
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStorePmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitDeviceFaultFromWalk
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessFaultAddress.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpSplitStoreHighProtectionFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedHighRamWordStoreFaultAddress
  ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamFromWalk
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Definition scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
        bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
        let rs := bv_extract 15 5 raw in
        let src := bv_extract 20 5 raw in
        let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width fmt in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists len second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn len (word_to_le_bytes w (read_freg h src))) in
          scalar_virtual_ranges true va w = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
          translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) /\
          pa_high = scalar_board_sig_version_write_pa_focused /\
          let decision := scalar_first_denied
            (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs) in
          (((snd second = 1%nat \/ snd second = 2%nat) /\ decision = None) \/
           (snd second = 3%nat \/ snd second = 6%nat) \/
           ((snd second = 1%nat \/ snd second = 2%nat) /\ decision = Some pa_high) \/
           (snd second = 4%nat /\ pmp_check (csr_pmp cs) eff pa_high W4 AccStore = false) \/
           ((snd second = 5%nat \/ snd second = 7%nat) /\ decision = None) \/
           ((snd second = 5%nat \/ snd second = 7%nat) /\ exists fault, decision = Some fault)) /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          bus_txns_step ram_bus walk_high ram_after ram_after /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & Hfs & raw & txns & tlb & ic & fmt
      & Hfetch & Hbus & Hopcode & Hfunct3 & Hmisaligned & Hactive & len & second & pa_low & pa_high
      & walk_low & walk_high & tlb_mid & tlb_data & Hplan & Hlow & Hallow_low & Hrange_low
      & Hhigh & -> & Hfault & Hwalk_low & Hwalk_high & Hpreserve).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width fmt) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (low_bytes := firstn len (word_to_le_bytes w value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (mem_after := mkSailPhysicalMemory (sys_rom sys) ram_after).
  assert (Hwidth : w = W4 \/ w = W8) by (destruct fmt; auto).
  set (prefix := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)
    ++ walk_high).
  assert (Haddressed : exists fault_va data_trace, forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w value)
        (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem_after) tr).
  { pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    set (pa_high := scalar_board_sig_version_write_pa_focused) in *.
    destruct Hfault as [(Hsize & Hallow_high) | [Hodd | [(Hsize & Hdenied) |
      [(Hsize & Hdenied) | [(Hsize & Hallow_high) | (Hsize & fault & Hdenied)]]]]].
    - destruct Hsize as [Hsize | Hsize].
      + set (chunk := W1).
        assert (Hchunk : snd second = width_bytes chunk) by exact Hsize.
        assert (Hnative : chunk = W1 \/ chunk = W2) by auto.
        set (payload := le_bytes_to_word64
          (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes w value))))).
        exists (fst second), (prefix ++ [(BusStore pa_high chunk payload, BusFault)]).
        intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
        destruct (scalar_exact_board_translated_ram_low_sig_high_store_native_device_fault_from_walks_width
          postfetch sys entry va pa_low w len second chunk walk_low walk_high tlb_mid tlb_data value
          Hmisaligned Hactive Hplan Hchunk Hnative Hlow Hallow_low Hrange_low Hhigh Hallow_high
          Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
          as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
            & _ & Hrelated & Hcache' & _ & Hframe).
        exists body, t_store.
        unfold prefix. rewrite <- app_assoc, <- app_assoc.
        exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
      + set (chunk := W2).
        assert (Hchunk : snd second = width_bytes chunk) by exact Hsize.
        assert (Hnative : chunk = W1 \/ chunk = W2) by auto.
        set (payload := le_bytes_to_word64
          (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes w value))))).
        exists (fst second), (prefix ++ [(BusStore pa_high chunk payload, BusFault)]).
        intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
        destruct (scalar_exact_board_translated_ram_low_sig_high_store_native_device_fault_from_walks_width
          postfetch sys entry va pa_low w len second chunk walk_low walk_high tlb_mid tlb_data value
          Hmisaligned Hactive Hplan Hchunk Hnative Hlow Hallow_low Hrange_low Hhigh Hallow_high
          Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
          as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
            & _ & Hrelated & Hcache' & _ & Hframe).
        exists body, t_store.
        unfold prefix. rewrite <- app_assoc, <- app_assoc.
        exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - exists (fst second), prefix.
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_from_walks_width
        postfetch sys entry va pa_low w len second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hodd Hlow Hallow_low Hrange_low Hhigh
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - destruct Hsize as [Hsize | Hsize].
      + exists (fst second), prefix.
        assert (Hnative : W1 = W1 \/ W1 = W2) by auto.
        intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
        destruct (scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_from_walks_width
          postfetch sys entry va pa_low w len second W1 walk_low walk_high tlb_mid tlb_data value
          Hmisaligned Hactive Hplan Hnative Hsize Hlow Hallow_low Hrange_low Hhigh Hdenied
          Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
          as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
            & _ & Hrelated & Hcache' & _ & Hframe).
        exists body, t_store.
        exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
      + exists (fst second), prefix.
        assert (Hnative : W2 = W1 \/ W2 = W2) by auto.
        intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
        destruct (scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_from_walks_width
          postfetch sys entry va pa_low w len second W2 walk_low walk_high tlb_mid tlb_data value
          Hmisaligned Hactive Hplan Hnative Hsize Hlow Hallow_low Hrange_low Hhigh Hdenied
          Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
          as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
            & _ & Hrelated & Hcache' & _ & Hframe).
        exists body, t_store.
        exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - assert (Hw8 : w = W8).
      { destruct Hwidth as [Hword | Hwide]; [|exact Hwide].
        destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
        pose proof (f_equal snd Hsecond) as Hlength.
        change (snd second = (width_bytes w - len)%nat) in Hlength.
        rewrite Hword in Hfirst, Hlength.
        cbn [width_bytes width_bytes_Z] in Hfirst, Hlength.
        lia. }
      assert (Hlow_len : len = 4%nat).
      { destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
        pose proof (f_equal snd Hsecond) as Hlength.
        change (snd second = (width_bytes w - len)%nat) in Hlength.
        rewrite Hw8 in Hfirst, Hlength.
        cbn [width_bytes width_bytes_Z] in Hfirst, Hlength.
        lia. }
      subst len. unfold w in Hw8. destruct fmt; [discriminate |].
      exists (fst second), prefix.
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_pmp_fault_from_walks
        postfetch sys entry va pa_low second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hlow Hallow_low Hrange_low Hhigh Hdenied
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - assert (Hw8 : w = W8).
      { destruct Hwidth as [Hword | Hwide]; [|exact Hwide].
        destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
        pose proof (f_equal snd Hsecond) as Hlength.
        change (snd second = (width_bytes w - len)%nat) in Hlength.
        rewrite Hword in Hfirst, Hlength.
        cbn [width_bytes width_bytes_Z] in Hfirst, Hlength.
        lia. }
      unfold w in Hw8. destruct fmt; [discriminate |].
      assert (Hsize' : snd second = S (Nat.pred (snd second))) by lia.
      assert (Hcount : Nat.pred (snd second) = 4%nat \/ Nat.pred (snd second) = 6%nat) by lia.
      set (payload := le_bytes_to_word64
        (firstn 1 (firstn (snd second) (skipn len (word_to_le_bytes w value))))).
      exists (fst second), (prefix ++ [(BusStore pa_high W1 payload, BusFault)]).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_split_device_fault_from_walks
        postfetch sys entry va pa_low len second (Nat.pred (snd second)) walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hsize' Hcount Hlow Hallow_low Hrange_low Hhigh Hallow_high
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      unfold prefix. rewrite <- app_assoc, <- app_assoc.
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - assert (Hw8 : w = W8).
      { destruct Hwidth as [Hword | Hwide]; [|exact Hwide].
        destruct (scalar_paged_two_range_split va w len second Hplan) as (Hfirst & _ & Hsecond).
        pose proof (f_equal snd Hsecond) as Hlength.
        change (snd second = (width_bytes w - len)%nat) in Hlength.
        rewrite Hword in Hfirst, Hlength.
        cbn [width_bytes width_bytes_Z] in Hfirst, Hlength.
        lia. }
      unfold w in Hw8. destruct fmt; [discriminate |].
      assert (Hsize' : snd second = S (Nat.pred (snd second))) by lia.
      assert (Hcount : Nat.pred (snd second) = 4%nat \/ Nat.pred (snd second) = 6%nat) by lia.
      exists (scalar_fault_address (fst second) pa_high fault), prefix.
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_from_walks
        postfetch sys entry va pa_low len second (Nat.pred (snd second)) fault walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hsize' Hcount Hlow Hallow_low Hrange_low Hhigh Hdenied
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))). }
  destruct Haddressed as (fault_va & data_trace & Haddressed).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hclint Hhartid)
      as (body & t_store & Hstore & Hbusroute & Hrelated & Hcache' & Hframe & Hwrite).
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true w rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)).
    pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) ai (ST.Virtaddr va)
      (scalar_store_payload w value) error
      (entry, mem) (entry, mem) (body, mem_after) t_addr t_store Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w value) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (body, mem_after) (t_info ++ t_addr ++ t_store)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    assert (Hexec : exists tr,
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) (Sail.with_excinst_offset error (ST.Virtaddr va))
        (body, mem_after) tr).
    { destruct fmt.
      - eapply scalar_exact_board_fp32_execute_from_virtual_write_fault; eassumption.
      - eapply scalar_exact_board_fp64_execute_from_virtual_write_fault; eassumption. }
    destruct Hexec as [tr Hexec].
    exists body, tr. exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_raw_fp_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw fmt ExcStoreAccessFault fault_va
    ram_after (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hfunct3 Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & tr & Hproof);
      exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [constructor|]; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram ram_after (hart_icache trapped)).
        rewrite Hic. apply Hpreserve.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_ram_low_sig_high_store_access_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

