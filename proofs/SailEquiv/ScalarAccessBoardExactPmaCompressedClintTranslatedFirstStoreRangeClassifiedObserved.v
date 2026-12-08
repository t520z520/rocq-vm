(** * Compressed Observed replay of a store fault in its first translated CLINT fragment *)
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

From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require Import PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary SailRunDeterminism
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardControls
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedClintTranslatedFirstStoreRangeClassifiedRound
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify ScalarAccessSourceGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_compressed_clint_translated_first_store_range_fault_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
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
      let w := rvc_store_width encoding in
      let rs1 := rvc_store_base encoding in
      let imm := rvc_store_offset encoding in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      rvc_ordinary_store_bits half /\
      is_aligned va w = false /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 raw (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa tlb' walk len second,
          let chunk := scalar_uniform_width pa len in
          let candidate := fun i : nat => bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk) in
          let permit := fun i => pmp_check (csr_pmp cs) eff (candidate i) chunk AccStore in
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb') /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk (sys_ram sys) (sys_ram sys) /\
          scalar_virtual_ranges true va w = [(va, len); second] /\
          scalar_clint_window pa (Z.of_nat len) /\
          scalar_aligned_odd_range pa len = false /\
          translation_active cs eff = true /\
          ((forall i, (i < len / width_bytes chunk)%nat -> permit i = true) ->
            scalar_clint_native_register_rejected pa chunk)).



Theorem scalar_exact_board_observed_compressed_clint_translated_first_store_range_fault_mmio_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    (scalar_exact_board_observed_compressed_clint_translated_first_store_range_fault_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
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
  destruct (Hroute_admit half Hbits) as (Hform & Halign & Htranslated).
  set (encoding := rvc_ordinary_store_encoding half) in *.
  set (w := rvc_store_width encoding) in *.
  set (rs1 := rvc_store_base encoding) in *.
  set (rs2 := rvc_store_data_register encoding) in *.
  set (imm := rvc_store_offset encoding) in *.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & tlb' & walk & len & second & Htranslation & Hwalk & Hplan &
      Hrange & Hnative & Hactive_paging & Hreject).
  destruct (scalar_paged_two_range_split _ _ _ _ Hplan) as (Hlen & Hsplit & _).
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
  set (chunk := scalar_uniform_width pa len).
  set (candidate := fun i : nat => bv_add_Z pa (Z.of_nat i * width_bytes_Z chunk)).
  set (permit := fun i => pmp_check (csr_pmp cs) eff (candidate i) chunk AccStore).
  assert (Hfits : (width_bytes chunk <= len)%nat).
  { pose proof (scalar_uniform_width_covers pa len) as Hcovers.
    change ((len / width_bytes chunk) * width_bytes chunk = len)%nat in Hcovers.
    destruct (Nat.le_gt_cases (width_bytes chunk) len) as [Hle | Hgt]; [exact Hle|].
    rewrite Nat.div_small in Hcovers by exact Hgt. lia. }
  assert (Hbranch : exists denied : option nat,
    match denied with
    | Some i => (i < len / width_bytes chunk)%nat /\
        (forall j, (j < i)%nat -> permit j = true) /\ permit i = false
    | None => (width_bytes chunk <= len)%nat /\ scalar_clint_native_register_rejected pa chunk /\
        forall i, (i < len / width_bytes chunk)%nat -> permit i = true
    end).
  { destruct (ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify.scalar_split_store_permission_cases
      permit (len / width_bytes chunk)) as [Hallow | (d & Hd & Hdeny & Hbefore)].
    - exists None. exact (conj Hfits (conj (Hreject Hallow) Hallow)).
    - exists (Some d). exact (conj Hd (conj Hbefore Hdeny)). }
  destruct Hbranch as (denied & Hbranch).
  set (fault := match denied with
    | Some d => scalar_fault_address va pa (bv_add_Z pa (Z.of_nat d * width_bytes_Z chunk))
    | None => va
    end).
  set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false code fault).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  set (value := read_xreg h rs2).
  set (payload := le_bytes_to_word64
    (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w value)))).
  set (suffix := match denied with
    | Some _ => []
    | None => [(BusStore pa chunk payload, BusFault)]
    end).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_compressed_clint_translated_first_store_range_fault_from_fetch
    sys h s (input_step_no i) half tlb ic pa tlb' fetch_txns walk len [second] denied fetched t_fetch
    Hexact Hwait Hnone Hfetch_ok Hform Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hlen Hsplit Hplan Hrange Hnative Halign Hactive_paging Htranslation Hwalk Hbranch Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 2 (zext32 half) (decode16 half) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (negb _ && _)%bool; exact Hcoherent_fetch. }
  assert (Hfetch_requests : scalar_ram_macro_requests board fetch_txns)
    by (eapply scalar_successful_ram_transactions_routable; eassumption).
  assert (Hfetch_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hfetch_requests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hfetch_range) as Hfetch_mmio.
  change (board_mmio_trace board fetch_txns = []) in Hfetch_mmio.
  assert (Hmmio : board_mmio_trace board (fetch_txns ++ (walk ++ suffix)) =
    match denied with
    | Some _ => []
    | None => [(BusStore pa chunk
      (mmio_store_word chunk payload), BusFault)]
    end).
  { rewrite board_mmio_trace_app, Hfetch_mmio. cbn [app].
    change (board_mmio_trace board (walk ++ suffix) = board_mmio_trace board suffix) in Hprojection.
    rewrite Hprojection.
    destruct denied; [reflexivity |].
    unfold suffix. apply scalar_exact_board_clint_singleton_store_projection.
    unfold scalar_clint_window, width_bytes_Z in Hrange |- *. lia. }

  change (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    (bus_route_step board (MasterHart 0)) h sys
    (mkHartMacroObservation (HTrap false code fault) (fetch_txns ++ (walk ++ suffix))) htrap sys) in Hsource.
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault) (fetch_txns ++ (walk ++ suffix))).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  destruct denied.
  - eapply ScalarMmioTraceNoDeviceStoreFault with (fault := fault).
    + exact Hsource.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit, Hwaiting.
    + exact Hclock.
  - eapply ScalarMmioTraceStoreFault with (prefix := []) (fault := pa) (width := chunk)
      (value := mmio_store_word chunk payload)
      (tval := fault) (after_store := sys).
    + exact Hsource.
    + constructor.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit, Hwaiting.
    + exact Hclock.
Qed.
