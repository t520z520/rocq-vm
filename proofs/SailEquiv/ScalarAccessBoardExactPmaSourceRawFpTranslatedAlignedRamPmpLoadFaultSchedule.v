(** Source replay for a raw aligned FLW/FLD translated into RAM and denied by PMP. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaRawFpLoadVirtualFault
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSourceRamTrace BoardMmioTrace
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedAlignedFpLoadFaultBodiesNoDeviceFrames
  MacroSchedule
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardExactPmaTranslatedAlignedFpLoadPmpFaultBody
  ScalarAccessAlignedRange ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.
Import ListNotations.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt pa tlb_data fault reads,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_extract 20 12 raw in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    let w := scalar_fp_access_width fmt in
    is_aligned va w = true /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va reads (TransOk pa tlb_data) /\
    bus_txns_step ram_bus reads (sys_ram sys) (sys_ram sys) /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)]
      (reads ++ []) (LoadFault ExcLoadAccessFault va tlb_data) /\
    bus_txns_step ram_bus reads (sys_ram sys) (sys_ram sys) /\
    Forall scalar_ram_load_store_success reads /\
    board_mmio_trace board reads = [].

Definition scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys -> scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_case sys h ->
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
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & fmt & pa & tlb_data & fault & reads
    & Hfetch & Hfetch_bus & Hopcode & Hwidth & Halign & Hactive & Htranslation & Hwalk
    & Hphysical & Hdenied & Hload & Hdata_bus & Hsafe & Hmmio).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (w := scalar_fp_access_width fmt).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s fetch_txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (target := va).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va reads pa tlb_data w Htranslation)
    as Hpa_align_eq.
  assert (Hpa_aligned : is_aligned pa w = true).
  { rewrite Hpa_align_eq. exact Halign. }
  change (scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault) in Hdenied.
  rewrite (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa w pma_ram_attrs Hpa_aligned)
    in Hdenied.
  destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmpdeny;
    cbn [scalar_first_denied] in Hdenied; [discriminate|injection Hdenied as <-].
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_ram_attrs).
  { unfold sail_physical_byte_range in Hphysical. apply bool_decide_eq_true_1 in Hphysical as [Hbase Htop].
    change (0x80000000 <= bv_unsigned pa) in Hbase.
    change (bv_unsigned pa + width_bytes_Z w <= 0x100000000) in Htop.
    assert (Hw : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true. change (bv_unsigned pa < 72057594037927936). lia. }
    exact (proj1 (scalar_sail_board_ram_pma_allows 0x80000000 0 pa (width_bytes_Z w)
      ltac:(lia) Hw Hbase Htop Hvalid)). }
  destruct (@scalar_exact_board_raw_fp_load_from_virtual_fault SailFloatOps
    sys h s (input_step_no i) raw fmt ExcLoadAccessFault target
    (fun data_txns => data_txns = reads)
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfp Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm eff (fun _ => HpmmM))
    ltac:(intros entry postfetch' ai Hhart Hcache Hcontrols;
      destruct (scalar_exact_board_translated_aligned_fp_load_pmp_fault_body_no_device_frames postfetch' sys va pa fmt reads
        tlb_data pma_ram_attrs Halign Hactive Htranslation Hwalk Hsingle Hpaging Hsatp Hpmp
        Hpmpdeny Hpma entry Hhart Hcache Hcontrols
        )
        as (translated & data & devices & tr & (Hdata & Hdevices) & Hvirtual & Hload' & Hbus'
          & Hprojection & Htranslated & Hcache' & Hframe);
      exists translated, tlb_data, (ST.E_Load_Access_Fault tt), data, tr;
      split; [exact Hdata|]; split; [constructor|];
      split; [exact Hload'|]; split; [now rewrite Hdata|];
      split; [now rewrite Hdata; exact Hsafe|];
      split; [exact Htranslated|]; split; [exact Hcache'|]; split; [exact Hframe|]; exact Hvirtual)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcLoadAccessFault))) Hfixed)
    as (trapped & data_txns & Hobserved & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) target)
    (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs. split; [exact Hmem|]. split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _]. eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact]. change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic. exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hfetch Hfetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split; [left; exact Hlabel|destruct Hclocked as [[Hsilent _ _] _]; exact Hsilent].
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_translated_aligned_ram_pmp_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
