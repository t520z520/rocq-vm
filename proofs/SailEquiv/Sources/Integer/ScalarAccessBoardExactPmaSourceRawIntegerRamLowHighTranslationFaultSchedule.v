(** * Source replay for an integer store whose low fragment writes RAM and high translation faults *)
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome XRegBridge.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessPaging ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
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

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpSplitStoreHighTranslationFault
  ScalarAccessBoardExactPmaRawIntegerRamLowHighTranslationExecuteAdapter.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRawIntegerRoutedWrittenRamFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessRawFpMemoryEncoding ScalarAccessGeometry.

Definition scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w first pa_low mid_tlb exc walk_low walk_high,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let ram_after := mem_write_bytes (sys_ram sys) pa_low
      (firstn (Z.to_nat first) (word_to_le_bytes w (read_xreg h src))) in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
    translate_addr_direct cfg cs mid_tlb priv AccStore (@add_vec_int 64 va first) walk_high (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high ram_after ram_after /\
    (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_case sys h ->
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
    as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w
      & first & pa_low & mid_tlb & exc & walk_low & walk_high
      & Hfetch & Hbus & Hopcode & Hmisaligned & Hactive & Hfirst & Hsplit
      & Hlow & Hallow & Hrange & Hhigh & Hwalk_low & Hwalk_high & Hpreserve).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  assert (Hwidth_range : 1 <= width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  pose proof (sail_scalar_page_split va _ Hwidth_range) as Hsail_split.
  rewrite <- Hsplit in Hsail_split.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (value := read_xreg h src).
  set (low_bytes := firstn (Z.to_nat first) (word_to_le_bytes w value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (mem_after := mkSailPhysicalMemory (sys_rom sys) ram_after).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (data_trace := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high).
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body exception data_txns tr,
      data_txns = data_trace /\
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_txns
        (StoreFault exc (@add_vec_int 64 va first) [] mid_tlb) /\
      bus_txns_step bus data_txns sys (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch mid_tlb) body /\
      R_scalar_direct_translation_cache mid_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z w)))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception (@add_vec_int 64 va first),
          sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    assert (Hva : va = bv_add (read_xreg postfetch rs) (sext64 imm)).
    { unfold va, postfetch. cbn [set_tlb set_icache]. reflexivity. }
    assert (Hprofile : hart_scalar_paging_profile postfetch) by (unfold postfetch; exact Hpaging).
    assert (Hsatp' : hart_satp_mode_legal postfetch) by (unfold postfetch; exact Hsatp).
    assert (Hlegal : sv39_pmp_addresses_legal (csr_pmp (hart_csr postfetch)))
      by (unfold postfetch; exact Hpmp).
    assert (Hstatus' : scalar_mstatus_mode_legal (csr_mstatus (hart_csr postfetch)))
      by (unfold postfetch; exact Hstatus).
    assert (Hregisters : scalar_paging_registers (hart_csr postfetch) eff entry).
    { pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hprofile Hsatp') as Hr.
      unfold postfetch in Hr. cbn [set_tlb set_icache] in Hr. exact Hr. }
    destruct (scalar_exact_board_raw_integer_ram_low_high_translation_fault_from_walks
      postfetch mid_tlb entry (sys_rom sys) (sys_ram sys) va pa_low w first value exc
      walk_low walk_high
      Hentry Hcache Hprofile Hsatp' Hlegal Hentrycontrols
      Hmisaligned Hfirst Hsail_split Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high)
      as (body & exception & tr & Hrelated & Hcache' & Hframe & Hkind & Hstore & Hram_bus & Hsafe & Hwrite).
    destruct Hwrite as (Hforall & Hwrite).
    assert (Hroute : bus_txns_step bus
      (walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high)
      sys (scalar_source_board_ram sys ram_after)).
    { unfold low_bytes, ram_after.
      rewrite <- app_assoc in Hsafe, Hforall.
      exact (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _ Hsingle
        (scalar_successful_ram_transactions_routable board _ _ _ Hforall Hsafe) Hsafe). }
    unfold data_trace, low_bytes in Hstore.
    rewrite <- app_assoc in Hstore.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry
      (board_memory sys) true w rs imm Hentry Hstatus' Hregisters HS Hpmm')
      as (t_info & t_addr & _ & Hinfo & Haddr & _).
    destruct (sail_rX_bits_runs reject_effects entry src) as (t_read & Hread_reg).
    rewrite <- (R_hart_xregs postfetch entry Hentry src) in Hread_reg.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board (board_memory sys) _ _ _ _ _ _ Hread_reg) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T e [regs physical]; reflexivity)
      imm (ST.Regidx rs) (ST.Regidx src) w value
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body)
      (scalar_address_exception_context exception (@add_vec_int 64 va first))
      (sail_pc body) (entry, board_memory sys) (entry, board_memory sys)
      (entry, board_memory sys) (body, mem_after) t_read t_info t_addr tr
      Hread Hinfo Haddr Hwrite)
      as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    change (sail_run handle
      (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z w)))
      (entry, board_memory sys)
      (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception (@add_vec_int 64 va first), sail_pc body))
        (ST.Virtaddr va)) (body, mem_after) (t_read ++ t_info ++ t_addr ++ tr)%list) in Hexec.
    exists body, exception, data_trace, (t_read ++ t_info ++ t_addr ++ tr)%list.
    split; [reflexivity|]. split; [exact Hkind|]. split; [exact Hstore|].
    split; [exact Hroute|]. split; [exact Hrelated|]. split; [exact Hcache'|].
    split; [exact Hframe|].
    exact Hexec. }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  destruct (@scalar_exact_board_raw_integer_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw w exc (@add_vec_int 64 va first)
    ram_after (fun txns => txns = data_trace)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & exception & data_txns & tr & Hshape & Hkind & Hproof);
      exists body, mid_tlb, exception, data_txns, tr;
      split; [exact Hshape|]; split; [exact Hkind|exact Hproof])
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) (@add_vec_int 64 va first))
    (fetch_txns ++ data)).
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
          (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_ram_low_high_translation_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

