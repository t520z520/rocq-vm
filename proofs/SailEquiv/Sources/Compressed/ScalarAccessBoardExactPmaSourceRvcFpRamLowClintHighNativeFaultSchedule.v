(** * Source replay for a compressed FP store with a low RAM write and a high protection fault *)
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
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits ScalarAccessBoardExactPmaClintNarrowWindowSource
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessFaultAddress.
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedRamLowClintHighStoreNativeDeviceFaultFromWalk.

Definition scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
    exists half fetch_txns tlb ic rs src (imm : bv 12) len second pa_low pa_high mid_tlb tlb' walk_low walk_high,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let ram_mid := mem_write_bytes (sys_ram sys) pa_low
      (firstn len (word_to_le_bytes W8 (read_freg h src))) in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, len); second] /\
    scalar_clint_window pa_high (Z.of_nat (snd second)) /\
    scalar_aligned_odd_range pa_high (snd second) = false /\
    scalar_clint_native_register_rejected pa_high (scalar_uniform_width pa_high (snd second)) /\
    (forall i, (i < snd second / width_bytes (scalar_uniform_width pa_high (snd second)))%nat ->
      pmp_check (csr_pmp cs) eff
        (bv_add_Z pa_high (Z.of_nat i * width_bytes_Z (scalar_uniform_width pa_high (snd second))))
        (scalar_uniform_width pa_high (snd second)) AccStore = true) /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len = true /\
    translate_addr_direct cfg cs mid_tlb priv AccStore (fst second) walk_high
      (TransOk pa_high tlb') /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_mmio_attrs) = None /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high ram_mid ram_mid /\
    (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_mid ic).

Definition scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_case sys h ->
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
    as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & src & imm
      & len & second & pa_low & pa_high & mid_tlb & tlb' & walk_low & walk_high
      & Hfetch & Hbus & Hdecode16 & Hmisaligned & Hactive & Hplan & Hwindow & Hodd & Hnative
      & Hpermit & Hlow & Hallow & Hrange & Hhigh & Hhighchecks & Hwalk_low & Hwalk_high & Hpreserve).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (value := read_freg h src).
  set (low_bytes := firstn len (word_to_le_bytes W8 (read_freg h src))).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (mem_after := mkSailPhysicalMemory (sys_rom sys) ram_after).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (fault_va := fst second).
  set (chunk := scalar_uniform_width pa_high (snd second)).
  set (payload_high := le_bytes_to_word64
    (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes W8 value))))).
  set (device_txn := (BusStore pa_high chunk payload_high, BusFault)).
  set (data_trace := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)
    ++ walk_high ++ [device_txn]).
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
      scalar_address_exception ExcStoreAccessFault exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 (read_freg h src)) data_txns
        (StoreFault ExcStoreAccessFault fault_va [] tlb') /\
      bus_txns_step bus data_txns sys (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb') body /\
      R_scalar_direct_translation_cache tlb' body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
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
    destruct (scalar_exact_board_translated_ram_low_clint_high_store_native_device_fault_from_walks
      postfetch sys entry va pa_low pa_high len second walk_low walk_high mid_tlb tlb'
      (read_freg postfetch src)
      Hmisaligned Hactive Hplan Hwindow Hodd Hnative Hpermit Hlow Hallow Hrange
      Hhigh Hhighchecks Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hprofile Hsatp'
      Hentrycontrols Hhartid Hlegal)
      as (mid & body & ttrans_low & ttrans_high & traw & Htrans_low & Htrans_high
        & Hptw_low & Hptw_high & Hwrite & Hstore & Hroute_raw & Hprojection
        & Hrelated & Hcache' & Hclint' & Hframe).
    assert (Hroute : bus_txns_step bus data_trace sys (scalar_source_board_ram sys ram_after)).
    { exact Hroute_raw. }
    set (mem := board_memory sys).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hprofile Hsatp') as Hregs.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W8 rs imm
      Hentry Hstatus' Hregs HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)).
    pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
      (scalar_store_payload W8 (read_freg h src)) error
      (entry, mem) (entry, mem) (body, mem_after) t_addr traw Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
        (scalar_store_payload W8 (read_freg h src)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (body, mem_after) (t_info ++ t_addr ++ traw)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|]. cbn beta. exact Hexplicit. }
    destruct (scalar_exact_board_fp64_execute_from_virtual_write_fault
      postfetch entry body mem mem_after rs src imm _ _ Hentry Hvirtual) as (tr & Hexec).
    assert (Hexception : scalar_address_exception ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt))
      by constructor.
    exists body, (ST.E_SAMO_Access_Fault tt), data_trace, tr.
    split; [reflexivity|]. split; [exact Hexception|]. split; [exact Hstore|].
    split; [exact Hroute|]. split; [exact Hrelated|]. split; [exact Hcache'|].
    split; [exact Hframe|exact Hexec]. }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  destruct (@scalar_exact_board_observed_rvc_fp_store_from_routed_written_ram_fault_classified SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm compressed ExcStoreAccessFault fault_va
    ram_after (fun txns => txns = data_trace)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & exception & data_txns & tr & Hshape & Hkind & Hproof);
      exists body, tlb', exception, data_txns, tr;
      split; [exact Hshape|]; split; [exact Hkind|exact Hproof])
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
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
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_native_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

