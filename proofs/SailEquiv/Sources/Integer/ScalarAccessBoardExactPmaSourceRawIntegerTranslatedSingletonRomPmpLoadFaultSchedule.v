(** * Source replay for a translated misaligned integer ROM load rejected by PMP *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement ScalarAccessGeometry
  MemComposition ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  BoardMmioTrace
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaTranslatedSingletonRomLoadPmpFault ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultRound.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists (raw : bv 32) fetch_txns tlb ic (w : AccessWidth) (signed : bool)
    pa fault walk tlb_mid,
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let rd := bv_extract 7 5 raw in
    let imm := bv_extract 20 12 raw in
    raw = encode_load w signed imm rs rd /\
    (w = W8 -> signed = true) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va w = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_mid) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_rom_attrs /\
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa (width_bytes w) = true /\
    bv_unsigned pa + width_bytes_Z w < bv_modulus 64 /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_rom_attrs) = Some fault.

Definition scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) Hpmm_machine].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & signed & pa & fault &
    walk & tlb_mid & Hfetch & Hbus & Hopcode & Hwidth & Hmis & Hactive & Hplan &
    Htranslate & Hwalk & Hpma_rom & Hrom & Hnowrap & Hdenied).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys) Hboundary Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatching).
  set (rs := bv_extract 15 5 raw) in *.
  set (rd := bv_extract 7 5 raw) in *.
  set (imm := bv_extract 20 12 raw) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  set (code := exception_code ExcLoadAccessFault).
  assert (Hencoded :
    scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_load w signed imm rs rd) (decode32 (encode_load w signed imm rs rd)) tlb ic)
      (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch).
  { pose proof Hmatching as Hmatching_encoded. rewrite Hopcode in Hmatching_encoded. exact Hmatching_encoded. }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  assert (Hnone_interrupt : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None) by exact Hnone.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa AccLoad
    walk sys Hsingle Htranslate Hwalk) as Hroute.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (fault_va := scalar_fault_address va pa fault).
  assert (Hbody : scalar_exact_board_translated_load_access_fault_body
    sys h_read va fault_va w tlb_mid
    (fun data devices => exists reads, data = walk ++ reads /\ devices = [])).
  { intros body Hhart Hcache Hhartid Hclint Hcontrols.
    destruct (scalar_exact_board_translated_singleton_rom_load_pmp_fault_from_walk
      h_read sys body va pa fault w walk tlb_mid Hmis Hactive Hplan Htranslate
      Hpma_rom Hrom Hnowrap Hdenied Hwalk Hroute Hhart Hcache Hpaging Hsatp Hcontrols Hlegal)
      as (translated & ttrans & tread & reads & prefix_len & Htranslation & Hwalk_run & Hvirtual
        & Hload & Hdata_bus & Hprojection & Hbytes & Hprefix & Htranslated & Htranslated_cache & Hframe).
    exists translated, (walk ++ reads), [], tread.
    split; [now exists reads|].
    exact (conj Hvirtual (conj Hload (conj Hdata_bus
      (conj Hprojection (conj Htranslated (conj Htranslated_cache Hframe)))))). }
  destruct (scalar_exact_board_translated_load_access_fault_from_fetch
    sys h s (input_step_no i) signed imm rs rd w tlb ic tlb_mid fetch_txns fetched t_fetch
    fault_va _ Hwidth Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus
    Hlegal Heffective_pmm Hbody Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & (reads_low & Hdata & Hdevices)
      & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst waiting final trace.
  set (htrap := apply_trap (set_icache (set_tlb h tlb_mid) ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap expected).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s expected Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hsilent _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hsilent).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Hic : hart_icache htrap = ic).
      { unfold htrap, apply_trap.
        match goal with
        | |- context [take_trap ?csr ?mode ?pc ?irq ?code0 ?addr] =>
            destruct (take_trap csr mode pc irq code0 addr) as [[trap_mode trap_pc] trap_csr]
        end. reflexivity. }
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
        Hcoherent Hfetch Hbus)). }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  unfold scalar_ram_macro_requests in Hfetch_requests.
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply List.Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ data_trace) = devices).
  { rewrite (board_mmio_trace_app board fetch_txns data_trace), Hfetch_mmio. exact Hprojection. }
  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys
    (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace Hmachine Hexit Htick
    (Hadmit sys h eq_refl Hmachine) Hrun).
Qed.
