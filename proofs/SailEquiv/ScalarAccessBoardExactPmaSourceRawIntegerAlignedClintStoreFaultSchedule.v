(** * Source replay for a translated aligned integer STORE fault at CLINT *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule SeqMacroOutcome SailMacroOutcome ICacheBoundary BoundaryOutcomeAgreement
  ScalarAccessGeometry MemComposition ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  BoardMmioTrace
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessTranslatedAlignment
  ScalarAccessSourceRamTrace
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreRound ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaBareDeviceStoreWidth.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_aligned_clint_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic w pa tlb_data walk,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    let rs1 := bv_extract 15 5 raw in
    let rs2 := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs1 rs2 /\
    let va := bv_add (read_xreg h rs1) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va w = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    bv_unsigned pa < 0x020C0000 /\
    0x02000000 < bv_unsigned pa + width_bytes_Z w /\
    (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
      scalar_clint_native_register_rejected pa w).

Definition scalar_exact_board_source_raw_integer_aligned_clint_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_aligned_clint_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_aligned_clint_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_aligned_clint_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & fetch_txns & tlb & ic & w & pa & tlb_data & walk
    & Hfetch & Hbus & Hopcode & Halign & Htranslate & Hwalk & Hstart & Hend & Hroute).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatch).
  set (rs1 := bv_extract 15 5 raw) in *.
  set (rs2 := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs1) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  assert (Hencoded : scalar_exact_board_fetch_match h
      (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 (encode_store w imm rs1 rs2) (decode32 (encode_store w imm rs1 rs2)) tlb ic)
      (ST.F_Base (encode_store w imm rs1 rs2)) tlb fetched t_fetch).
  { now rewrite <- Hopcode. }
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact HpmmM. }
  destruct (scalar_exact_board_clint_translated_aligned_store_fault_from_fetch
    sys h s (input_step_no i) w imm rs1 rs2 tlb ic pa tlb_data fetch_txns walk fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hencoded Hpaging Hsatp Hstatus Hpmp Heffective_pmm
    Halign Htranslate Hwalk Hstart Hend Hroute Hepc Hsd (fun _ => Hgva)
    (Hvec (exception_code ExcStoreAccessFault)))
    as (expected & expected_trace & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  set (code := exception_code ExcStoreAccessFault).
  set (trapped := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (value := read_xreg h rs2).
  set (allowed := pmp_check (csr_pmp cs) eff pa w AccStore).
  set (suffix := if allowed then [scalar_clint_window_store_fault_txn pa w value] else []).
  assert (Hnext_boundary : @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors
    sys_final trapped final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hpath _ _] _].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
      assert (Hic : hart_icache trapped = ic).
      { unfold trapped, apply_trap.
        match goal with
        | |- context [take_trap ?csr ?mode ?pc ?irq ?code ?addr] =>
            destruct (take_trap csr mode pc irq code addr) as [[trap_mode trap_pc] trap_csr]
        end. reflexivity. }
      rewrite Hic.
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
        Hcoherent Hfetch Hbus)). }
  assert (Hwindow : scalar_clint_window pa (width_bytes_Z w)).
  { pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore
      va walk pa tlb_data w Htranslate Halign) as Hpa.
    assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    destruct (scalar_clint_aperture_intersection_cases pa (width_bytes_Z w) Hwidth Hstart Hend)
      as [Hinside | Hedge]; [exact Hinside|].
    pose proof (scalar_clint_aperture_edge_crossing_unaligned pa w Hedge) as Hbad.
    congruence. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { unfold scalar_ram_macro_requests in Hfetch_requests.
    eapply Forall_impl; [exact Hfetch_requests|]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ (walk ++ suffix)) =
    if allowed then [(BusStore pa w (mmio_store_word w
      (le_bytes_to_word64 (word_to_le_bytes w value))), BusFault)] else []).
  { rewrite board_mmio_trace_app, Hfetch_mmio.
    exact (scalar_exact_board_clint_translated_store_fault_projection cs priv tlb tlb_data va pa w value
      walk (sys_ram sys) Htranslate Hwalk Hwindow). }
  assert (Hobs : sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
    s (board_memory sys) waiting trace (macro_boundary_outcome
      (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ (walk ++ suffix)))))
    by (unfold handle, board_memory, code, va; rewrite Hwaiting, Hexit;
        cbn [macro_boundary_outcome]; exact Hobserved).
  exists sys_final, trapped,
    (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ (walk ++ suffix))).
  split.
  { exact Hmemory. }
  split; [exact Hnext_boundary|].
  split.
  - split; [right; now exists sys|].
    destruct Hclock as [[Hpath _ _] _]. exact Hpath.
  - exact Hobs.
Qed.

Theorem scalar_exact_board_source_raw_integer_aligned_clint_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_aligned_clint_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_aligned_clint_store_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
