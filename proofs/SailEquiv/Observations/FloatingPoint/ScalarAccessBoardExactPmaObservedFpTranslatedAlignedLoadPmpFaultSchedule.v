(** * A matched translated aligned floating load rejected by PMP *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism MacroSchedule SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardControls
  ScalarAccessFpLoadExecution ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaTranslatedAlignedFpLoadPmpFaultBody
  ScalarAccessDataPmaAccess ScalarAccessAlignedRange ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardRamPma ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition pmp_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_translated_aligned_fp_load_pmp_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc raw fmt,
      let w := scalar_fp_access_width fmt in
      let rs := bv_extract 15 5 raw in
      let imm := bv_extract 20 12 raw in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = false /\ ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\ fp_enabled cs = true /\
      is_aligned va w = true /\ translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        exists pa tlb_data fault (walk reads : list (BusReq * BusResp)),
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa tlb_data) /\
          bus_txns_step pmp_bus walk (sys_ram sys) (sys_ram sys) /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes (scalar_fp_access_width fmt)) = true /\
          scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
            (width_bytes (scalar_fp_access_width fmt)) pma_ram_attrs) = Some fault /\
          scalar_read_ranges translate_addr_direct cfg cs (hart_priv h) [] tlb [(va, width_bytes (scalar_fp_access_width fmt))]
            (walk ++ reads) (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb_data) /\
          bus_txns_step pmp_bus (walk ++ reads) (sys_ram sys) (sys_ram sys) /\
          Forall scalar_ram_load_store_success (walk ++ reads) /\
          board_mmio_trace board (walk ++ reads) = []).

Theorem scalar_exact_board_observed_translated_aligned_fp_load_pmp_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_aligned_fp_load_pmp_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & fault_priv & context & fault_pc & raw & fmt & Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfp & Halign & Hactive_page & Htranslated).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive. eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_base_trap_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace cause address fault_priv context fault_pc
    info raw (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed Hraw)
    as (Hwait & fetch_txns & tlb & ic & fetched & t_fetch & Hmatching & Hfetch_ok).
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & tlb_data & fault & walk & reads & Hsrc & Hwalk & Hphysical & Hdenied & Hreadranges & Hdatabus & Hsuccess & Hmmio).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i) waiting final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  set (w := scalar_fp_access_width fmt). set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw). set (cs := hart_csr h). set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad). set (va := bv_add (read_xreg h rs) (sext64 imm)).
  assert (Hpa_aligned : is_aligned pa w = true).
  { pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa
      tlb_data w Hsrc) as Hsame. rewrite Hsame. exact Halign. }
  change (scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault) in Hdenied.
  rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa w
    pma_ram_attrs Hpa_aligned) in Hdenied.
  destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp; cbn in Hdenied; [discriminate|].
  injection Hdenied as <-.
  set (code := exception_code ExcLoadAccessFault).
  set (fault_va := scalar_fault_address va pa pa).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  assert (Htarget : fault_va = va).
  { unfold fault_va, scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_ram_attrs).
  { unfold sail_physical_byte_range in Hphysical.
    apply bool_decide_eq_true_1 in Hphysical as [Hbase Htop].
    change (0x80000000 <= bv_unsigned pa) in Hbase.
    change (bv_unsigned pa + width_bytes_Z w <= 0x100000000) in Htop.
    assert (Hw : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    exact (proj1 (scalar_sail_board_ram_pma_allows 0x80000000 0 pa (width_bytes_Z w)
      ltac:(lia) Hw Hbase Htop Hvalid)). }
  assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys h_read va fault_va w tlb_data
      (fun data devices => data = walk /\ devices = [])).
  { rewrite Htarget. intros entry Hhart Hcache Hhartid Hclint Hcontrols.
    destruct (scalar_exact_board_translated_aligned_fp_load_pmp_fault_body h_read sys va pa fmt walk
      tlb_data pma_ram_attrs Halign Hactive_page Hsrc Hwalk Hsingle Hpaging Hsatp Hlegal Hpmp Hpma
      entry Hhart Hcache Hcontrols Hclint Hhartid)
      as (post & data & devices & t & Hdata & Hdevices & Hprojection & Hload & Hbus & Hrelated
        & Hcache' & Hregs & Hread).
    exists post, data, devices, t.
    split; [now split|]. split; [exact Hread|]. split; [exact Hload|].
    split; [exact Hbus|]. split; [exact Hprojection|].
    exact (conj Hrelated (conj Hcache' Hregs)). }
  destruct (scalar_exact_board_translated_fp_load_access_fault_from_fetch
    sys h s (input_step_no i) raw fmt tlb ic tlb_data fetch_txns fetched t_fetch fault_va _
    Hopcode Hwidth Hfp Hexact Hwait Hnone Hfetch_ok Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & (Hdata & Hdevices) & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(split; [reflexivity|apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split. - eapply rt_trans; [exact Hreach|]. destruct Hclock as [[Hschedule _ _] _]. exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext]. change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Htrap_cache : forall hs irq trap_code tval, hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
      { intros hs irq trap_code tval. unfold apply_trap. destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs) irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
      unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns) by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio_all : board_mmio_trace board (fetch_txns ++ data_trace) = devices).
  { rewrite (board_mmio_trace_app board fetch_txns data_trace), Hfetch_mmio. exact Hprojection. }
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (bus_route_step board (MasterHart 0)) h sys (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|]. rewrite Hdevices in Hmmio_all.
  eapply ScalarMmioTraceReadPrefixFault with (prefix := []) (fault := fault_va).
  - exact Hsource. - constructor. - exact Hmmio_all. - reflexivity.
  - now rewrite Hexit, Hwaiting. - exact Hclock.
Qed.
