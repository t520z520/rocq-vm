(** * Observed replay of aligned translated SIG version store faults *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessExecuteStore.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome HartStateEquiv FenceEquiv PCBridge ScalarAccessDirectTranslationCache ScalarAccessFpStoreExecution ScalarAccessOrdinaryTrapHandler
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  BoardMmioTrace ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessActiveFetchInstructionBits ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintNarrowLoadFault ScalarAccessBoardExactPmaClintNarrowFaultRound.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedStorePmpRound.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreVirtual
  ScalarAccessBoardExactPmaClintNarrowWindowRound
  ScalarAccessBoardExactPmaClintAlignedRejectedStoreRound.

From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreFaultRound.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpRoutedStoreFault
  ScalarAccessBoardExactPmaFpTranslatedSigVersionStoreWidthFaultBody
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarAccessFpStoreExecution
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessBoardSourceTranslationFault.
From RocqVM.ISA Require Import Ast.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_translated_fsd_sig_version_width_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc raw,
      let rs := bv_extract 15 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
      fp_enabled cs = true /\
      is_aligned va W8 = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        let pa := scalar_board_sig_version_write_pa_focused in
        exists tlb' walk,
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb') /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) /\
          translation_active cs eff = true).

Theorem scalar_exact_board_observed_translated_fsd_sig_version_width_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_fsd_sig_version_width_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & raw &
      Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfs & Halign & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address fault_priv context fault_pc
    info raw (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed Hraw)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & _).
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (tlb' & walk & Htranslation & Hwalk & Hactive_data).
  set (pa := scalar_board_sig_version_write_pa_focused).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  set (rs := bv_extract 15 5 raw).
  set (src := bv_extract 20 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (code := exception_code ExcStoreAccessFault).
  set (allowed := pmp_check (csr_pmp cs) eff pa W8 AccStore).
  set (value := read_freg h src).
  set (suffix := if allowed then [(BusStore pa W8 (le_bytes_to_word64 (word_to_le_bytes W8 value)), BusFault)] else []).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  assert (Hcanonical : forall entry,
    R_hart (set_icache (set_tlb h tlb) ic) entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body,
      R_hart (set_tlb (set_icache (set_tlb h tlb) ic) tlb') body /\
      R_scalar_direct_translation_cache tlb' body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) (walk ++ suffix) (StoreFault ExcStoreAccessFault va [] tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys /\
      exists tr, sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) tr).
  { intros entry Hhart Hcache Hcontrols Hpmm' HS Hhartid.
    assert (Hbad_width : W8 <> W4) by discriminate.
    assert (Hfail : allowed = false \/ W8 <> W4) by (right; exact Hbad_width).
    pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
    pose proof (scalar_exact_board_translated_sig_version_fsd_width_fault_body
      (set_icache (set_tlb h tlb) ic) sys imm rs src walk tlb') as Hbody.
    destruct (Hbody Halign Hactive_data Htranslation Hfail Hsingle Hwalk
      Hpaging Hsatp Hstatus Hlegal entry Hhart Hcache HS Hpmm' Hhartid Hcontrols)
      as (body & tr & Hexec & Hrelated & Hcache' & Hframe & Hstore & Hroute & _).
    exists body. split; [exact Hrelated|]. split; [exact Hcache'|].
    split; [exact Hframe|]. split; [exact Hstore|]. split; [exact Hroute|]. now exists tr. }
  destruct (scalar_exact_board_observed_fp_store_from_routed_execution_fault
    sys h s (input_step_no i) raw Fp64 ExcStoreAccessFault va (fun txns => txns = walk ++ suffix)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace cause address
    Hopcode Hwidth Hfs Hexact Hwait Hnone Hmatching Heffective_pmm
    ltac:(intros entry postfetch Hhart Hcache Hcontrols Hpmm' HS Hhartid;
      destruct (Hcanonical entry Hhart Hcache Hcontrols Hpmm' HS Hhartid)
        as (body & Hrelated & Hcache' & Hframe & Hstore & Hroute & tr & Hexec);
      exists body, tlb', (ST.E_SAMO_Access_Fault tt), (walk ++ suffix), tr;
      split; [reflexivity|]; split; [constructor|];
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))))
    Hepc Hsd (fun exc _ => conj (fun _ => Hstatus_bits) (Hvec (exception_code exc))) Hrun Hobserve)
    as (htrap & data & Hcause & Haddr & -> & Hsource & Hwaiting & Hmemory & Hclock &
        Hnext & Hcontrols & Hic).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  rewrite Hcause, Haddr in Hsource, Hobserve.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 4 raw (decode32 raw) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      now rewrite Hic. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ (walk ++ suffix)) =
    if allowed then [(BusStore pa W8 (mmio_store_word W8 (le_bytes_to_word64 (word_to_le_bytes W8 value))), BusFault)]
    else []).
  { rewrite board_mmio_trace_app, Hfetch_mmio.
    pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
      va pa W8 value cs priv tlb tlb' walk sys Halign ltac:(reflexivity) Htranslation
      Hwalk (scalar_exact_boundary_single_hart _ _ _ _ Hexact) ltac:(vm_compute; reflexivity))
      as (_ & _ & Hprojection).
    exact Hprojection. }
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (bus_route_step board (MasterHart 0)) h sys
    (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ (walk ++ suffix))) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ (walk ++ suffix))).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  destruct allowed.
  - eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := pa) (width := W8)
      (value := mmio_store_word W8 (le_bytes_to_word64 (word_to_le_bytes W8 value)))
      (tval := va) (after_store := sys).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
  - eapply ScalarMmioTraceNoDeviceStoreFault with (fault := va).
    + exact Hsource.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
Qed.
