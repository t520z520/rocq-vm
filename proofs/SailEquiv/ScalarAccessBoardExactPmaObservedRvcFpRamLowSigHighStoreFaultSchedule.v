(** * Replay a split compressed FP store with RAM writes before a SIG high-fragment fault *)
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
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStorePmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNativePmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreSplitPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreNonstandardFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedHighSigGeometry ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn SailScalarPhysicalBus ScalarAccessBoardSigStoreRouteFocused
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Inductive scalar_exact_board_sig_high_store_fault cs eff (len : nat) pa count : Prop :=
| SigHighStoreWidthFault :
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa count pma_mmio_attrs) = None ->
    scalar_uniform_width pa count <> W4 ->
    scalar_exact_board_sig_high_store_fault cs eff len pa count
| SigHighStoreWordPmpFault :
    len = 4%nat ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = false ->
    scalar_exact_board_sig_high_store_fault cs eff len pa count
| SigHighStoreNativePmpFault :
    (count = 1%nat \/ count = 2%nat) ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa count pma_mmio_attrs) = Some pa ->
    scalar_exact_board_sig_high_store_fault cs eff len pa count
| SigHighStoreSplitPmpFault count' denied :
    count = S count' ->
    (count' = 4%nat \/ count' = 6%nat) ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa count pma_mmio_attrs) = Some denied ->
    scalar_exact_board_sig_high_store_fault cs eff len pa count
| SigHighStoreNonstandardFault :
    (count = 3%nat \/ count = 6%nat) ->
    scalar_exact_board_sig_high_store_fault cs eff len pa count.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Definition scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists len second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn len (word_to_le_bytes W8 (read_freg h src))) in
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
          translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) /\
          range_contains sail_sig_base sail_sig_size pa_high W4 = true /\
          scalar_exact_board_sig_high_store_fault cs eff len pa_high (snd second) /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          bus_txns_step ram_bus walk_high ram_after ram_after /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_case sys h ->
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
    as (Hwait & Hnone & Hfs & half & txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode16 & Hmisaligned & Hactive & len & second & pa_low & pa_high
      & walk_low & walk_high & tlb_mid & tlb_data & Hplan & Hlow & Hallow_low & Hrange_low
      & Hhigh & Hsig & Hfault & Hwalk_low & Hwalk_high & Hpreserve).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  pose proof (scalar_exact_board_translated_high_sig_version_address
    cfg cs tlb_mid priv AccStore va len second walk_high pa_high tlb_data
    Hplan Hhigh Hsig) as Haddress.
  subst pa_high.
  set (pa := scalar_board_sig_version_write_pa_focused).
  set (value := read_freg h src).
  set (low_bytes := firstn len (word_to_le_bytes W8 value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (mem_after := mkSailPhysicalMemory (sys_rom sys) ram_after).
  set (high_width := scalar_uniform_width pa (snd second)).
  set (high_value := le_bytes_to_word64 (firstn (width_bytes high_width)
    (firstn (snd second) (skipn len (word_to_le_bytes W8 value))))).
  set (prefix := fun suffix => walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ suffix).
  assert (Haddressed : exists fault_va data_trace, forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem_after) tr).
  { pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    destruct Hfault as [Hallow_high Hwidth | Hlen Hdeny | Hlength Hdeny
      | count denied Hlength Hcount Hdeny | Hlength].
    - exists (fst second), (prefix (walk_high ++ [(BusStore pa high_width high_value, BusFault)])).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_device_fault_from_walks
        postfetch sys entry va pa_low len second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hlow Hallow_low Hrange_low Hhigh Hallow_high Hwidth
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hbusroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - exists (fst second), (prefix walk_high).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_pmp_fault_from_walks
        postfetch sys entry va pa_low second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive ltac:(now rewrite <- Hlen) Hlow ltac:(now rewrite <- Hlen)
        ltac:(now rewrite <- Hlen) Hhigh Hdeny Hwalk_low ltac:(now rewrite <- Hlen)
        Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hbusroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store. unfold mem_after, ram_after, prefix, low_bytes. rewrite Hlen.
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - exists (fst second), (prefix walk_high).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_native_pmp_fault_from_walks
        postfetch sys entry va pa_low len second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hlength Hlow Hallow_low Hrange_low Hhigh Hdeny
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hbusroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - exists (scalar_fault_address (fst second) pa denied), (prefix walk_high).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_split_pmp_fault_from_walks
        postfetch sys entry va pa_low len second count denied walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hlength Hcount Hlow Hallow_low Hrange_low Hhigh Hdeny
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hbusroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - exists (fst second), (prefix walk_high).
      intros entry postfetch Hentry Hcache Hentrycontrols Hclint Hhartid.
      destruct (scalar_exact_board_translated_ram_low_sig_high_store_nonstandard_fault_from_walks
        postfetch sys entry va pa_low len second walk_low walk_high tlb_mid tlb_data value
        Hmisaligned Hactive Hplan Hlength Hlow Hallow_low Hrange_low Hhigh
        Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
        as (mid & body & t_low & t_high & t_store & _ & _ & _ & _ & Hwrite & Hstore & Hbusroute
          & _ & Hrelated & Hcache' & _ & Hframe).
      exists body, t_store.
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))). }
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
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hclint Hhartid)
      as (body & t_store & Hstore & Hbusroute & Hrelated & Hcache' & Hframe & Hwrite).
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W8 rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)).
    pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
      (scalar_store_payload W8 value) error
      (entry, mem) (entry, mem) (body, mem_after) t_addr t_store Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
        (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (body, mem_after) (t_info ++ t_addr ++ t_store)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    destruct (scalar_exact_board_fp64_execute_from_virtual_write_fault
      postfetch entry body mem mem_after rs src imm _ _ Hentry Hvirtual) as (tr & Hexec).
    exists body, tr. exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_observed_rvc_fp_store_from_routed_written_ram_fault_classified SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm compressed ExcStoreAccessFault fault_va
    ram_after (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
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
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

Definition scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_fault_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs src (imm : bv 12),
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists len second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn len (word_to_le_bytes W8 (read_freg h src))) in
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
          translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) /\
          range_contains sail_sig_base sail_sig_size pa_high W4 = true /\
          scalar_exact_board_sig_high_store_fault cs eff len pa_high (snd second) /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          bus_txns_step ram_bus walk_high ram_after ram_after /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Theorem scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_ram_low_sig_high_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hfs & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  destruct Hmachine as [Hboundary HpmmM].
  pose proof Hboundary as Hinvariant.
  destruct Hboundary as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target
      & Hobserved & Htyped & Hcompressed & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute half Hbits sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (rs & src & imm & Hdecode16 & Hmisaligned & Hactive & len & second & pa_low & pa_high
      & walk_low & walk_high & tlb_mid & tlb_data & Hplan & Hlow & Hallow_low & Hrange_low
      & Hhigh & Hsig & Hfault & Hwalk_low & Hwalk_high & Hpreserve).
  destruct Hmatch as (Hfetch & Hfetch_bus & _).
  split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfs|].
  exists half, txns, tlb, ic, rs, src, imm.
  split; [exact Hfetch|]. split; [exact Hfetch_bus|]. split; [exact Hdecode16|].
  split; [exact Hmisaligned|]. split; [exact Hactive|].
  exists len, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
  repeat (first [assumption | progress split]).
Qed.
