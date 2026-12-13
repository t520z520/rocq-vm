(** * Observed replay of a committed RAM fragment followed by a rejected high SIG store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaObservedCompressedTrapFetch.
From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ClockBridge PCBridge FenceEquiv
  ScalarAccessExecuteStore ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation HartStateEquiv
  ScalarAccessOrdinaryTrapHandler ScalarAccessDirectTranslationCache ClintEquiv_Profile.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaCompressedTranslatedRamLowVariableHighStoreFaultRound
  ScalarAccessBoardExactPmaTranslatedRamLowSigHighStoreDeviceFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedHighSigStorePermissionGeometry
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify ScalarAccessSourceGeometry.

From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaRam.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_device_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall (half : word16), ST.instr_info_instbits info = bv_zero_extend 32 half ->
      let raw := zext32 half in
      let encoding := rvc_ordinary_store_encoding half in
      let rs1 := rvc_store_base encoding in
      let rs2 := rvc_store_data_register encoding in
      let imm := rvc_store_offset encoding in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      rvc_ordinary_store_bits half /\
      rvc_store_width encoding = W8 /\
      is_aligned va W8 = false /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 raw (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa len tlb_mid tlb' walk_low walk_high second,
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true /\
          (forall addr byte, ic !! addr = Some byte ->
            bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + Z.of_nat len <= bv_unsigned addr) /\
          translation_active cs eff = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high (TransOk scalar_board_sig_version_write_pa_focused tlb') /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore
            scalar_board_sig_version_write_pa_focused (snd second) pma_mmio_attrs) = None /\
          scalar_uniform_width scalar_board_sig_version_write_pa_focused (snd second) <> W4 /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (mem_write_bytes (sys_ram sys) pa (firstn len (word_to_le_bytes W8 (read_xreg h rs2))))
            (mem_write_bytes (sys_ram sys) pa (firstn len (word_to_le_bytes W8 (read_xreg h rs2))))).

Theorem scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_device_fault
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_compressed_translated_ram_low_sig_high_store_device_fault_input
    initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation chunk payload fault ram_mid,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h observation sys' h' /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys ram_mid) /\
    (chunk = W1 \/ chunk = W2) /\
    board_mmio_trace board (macro_bus_trace observation) =
      [(BusStore scalar_board_sig_version_write_pa_focused chunk (mmio_store_word chunk payload), BusFault)] /\
    macro_boundary_outcome observation = HTrap false (exception_code ExcStoreAccessFault) fault /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcStoreAccessFault) fault) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    (exists after_store,
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
        h sys observation h' after_store).

Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute_admit).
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
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause address
    (ST.Trap (fault_priv, context, fault_pc)) info (proj1 Hboundary) Hrun Hobserve
    ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Hroute_admit half Hbits) as (Hform & Hencoding_width & Halign & Htranslated).
  set (encoding := rvc_ordinary_store_encoding half) in *.
  set (rs1 := rvc_store_base encoding) in *.
  set (rs2 := rvc_store_data_register encoding) in *.
  set (imm := rvc_store_offset encoding) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & len & tlb_mid & tlb' & walk_low & walk_high & second & Hplan & Htranslation &
      Hallow_low & Hrange_low & Hdisjoint & Hactive_paging & Hhigh &
      Hallow_high & Hreject_high & Hwalk_low & Hwalk_high).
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
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (code := exception_code ExcStoreAccessFault).
  set (fault := fst second).
  set (low_bytes := firstn len (word_to_le_bytes W8 (read_xreg h rs2))).
  set (buffer := sbuf_enqueue_bytes_aux pa low_bytes).
  set (ram_mid := mem_write_bytes (sys_ram sys) pa low_bytes).
  set (written := scalar_source_board_ram sys ram_mid).
  set (pa_high := scalar_board_sig_version_write_pa_focused).
  set (chunk := scalar_uniform_width pa_high (snd second)).
  set (payload_high := le_bytes_to_word64
    (firstn (width_bytes chunk) (firstn (snd second) (skipn len (word_to_le_bytes W8 (read_xreg h rs2)))))).
  set (suffix := [(BusStore pa_high chunk payload_high, BusFault)]).
  set (terminal := [(BusStore pa_high chunk (mmio_store_word chunk payload_high), BusFault)]).
  set (data_trace := walk_low ++ scalar_drain_txns buffer ++ walk_high ++ suffix).
  set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fault).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys ram_mid)).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Hpaging_read : hart_scalar_paging_profile h_read) by exact Hpaging.
  assert (Hsatp_read : hart_satp_mode_legal h_read) by exact Hsatp.
  assert (Hchunk : chunk = W1 \/ chunk = W2).
  { destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hfirst & _ & Hsecond).
    assert (Hsize : (0 < snd second < 8)%nat).
    { pose proof (f_equal snd Hsecond) as Hlength.
    change (snd second = (8 - len)%nat) in Hlength.
      change (0 < Z.of_nat len < 8) in Hfirst.
      clear - Hlength Hfirst. lia. }
    destruct (scalar_sig_version_permitted_fragment_cases cs eff (snd second) Hsize Hallow_high)
      as [[_ Hword] | [[_ Hhalf] | [_ Hbyte]]].
    - contradiction.
    - right. exact Hhalf.
    - left. exact Hbyte. }
  assert (Hterminal : board_mmio_trace board suffix = terminal).
  { unfold suffix, terminal, pa_high. destruct Hchunk as [-> | ->]; reflexivity. }
  assert (Haccess : forall body,
    scalar_source_single_hart sys ->
    R_hart h_read body ->
    R_clint_hart_zero (sys_clint sys) body ->
    R_scalar_direct_translation_cache tlb body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    exists high tdata,
      let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
        ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
      let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault in
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 (read_xreg h rs2))
        (ST.Store ST.Data) ai false false false)
        (body, board_memory sys) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high, ctx, sail_pc high)))
        (high, mkSailPhysicalMemory (sys_rom sys) ram_mid) tdata /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 (read_xreg h rs2))
        data_trace (StoreFault ExcStoreAccessFault fault [] tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys written /\
      board_mmio_trace board data_trace = board_mmio_trace board suffix /\
      R_hart (set_icache (set_tlb h tlb') ic) high /\
      R_scalar_direct_translation_cache tlb' high /\
      R_clint_hart_zero (sys_clint written) high /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r high = ST.register_lookup r body)).
  { intros body Hsingle Hhart Hclint Hcache Hcontrols Hid.
    destruct (scalar_exact_board_translated_ram_low_sig_high_store_device_fault_from_walks
      h_read sys body va pa len second walk_low walk_high tlb_mid tlb' (read_xreg h rs2)
      Halign Hactive_paging Hplan Htranslation Hallow_low Hrange_low Hhigh
      Hallow_high Hreject_high Hwalk_low Hwalk_high Hsingle Hhart Hclint Hcache Hpaging_read Hsatp_read
      Hcontrols Hid Hlegal)
      as (mid & high & ttrans_low & ttrans_high & tdata & _ & _ & _ & _ &
        Hgenerated & Hsource & Hbus & Hprojection & Hhigh_hart & Hhigh_cache & Hhigh_clint & Hframe).
    exists high, tdata.
    split; [exact Hgenerated|]. split; [exact Hsource|]. split; [exact Hbus|].
    split.
    { rewrite Hterminal. exact Hprojection. }
    split; [|exact (conj Hhigh_cache (conj Hhigh_clint Hframe))].
    exact Hhigh_hart. }
  destruct (scalar_exact_board_compressed_translated_ram_low_variable_high_store_fault_from_fetch
    sys h s (input_step_no i) half tlb ic pa tlb' fetch_txns walk_low walk_high len second tlb_mid fetched t_fetch suffix fault
    Hexact Hwait Hnone Hfetch_ok Hform Hencoding_width Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Halign Hactive_paging Hplan Htranslation Hallow_low Hrange_low Haccess Hcoherent Hdisjoint
    Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols & Hcache).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - exact (conj Hcache Hnext). }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = terminal).
  { rewrite board_mmio_trace_app, Hfetch_mmio. cbn [app].
    change (board_mmio_trace board data_trace = board_mmio_trace board suffix) in Hprojection.
    now rewrite Hprojection, Hterminal. }
  exists sys', htrap, (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault) (fetch_txns ++ data_trace)),
    chunk, payload_high, fault, ram_mid.
  split.
  { change (final_mem = mkSailPhysicalMemory (sys_rom sys) ram_mid). exact Hmemory. }
  split; [exact Hnext_boundary|].
  split.
  { split; [right; now exists written|].
    destruct Hclock as [[Hschedule _ _] _]. exact Hschedule. }
  split; [reflexivity|]. split; [exact Hchunk|]. split; [exact Hmmio|]. split; [reflexivity|].
  split; [now rewrite Hexit, Hwaiting|].
  split; [exact Hclock|now exists written].
Qed.
