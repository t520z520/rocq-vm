(** * Source-driven dispatch for page-split raw FSW and FSD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBoundary
  SailPhysicalBus SailScalarPhysicalBus SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailRun SailBridge MacroSchedule ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaSourceRawFpStoreFirstTranslationTrap
  ScalarAccessBoardExactPmaSourceRawFpFirstWordPhysicalStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowStore
  ScalarAccessBoardExactPmaTranslatedFirstW8StoreRoute
  ScalarAccessBoardExactPmaFirstClintW8FragmentClassify
  ScalarAccessBoardExactPmaTranslatedFirstFpStoreRoute
  ScalarAccessBoardExactPmaTranslatedAcceptedFirstClintRange
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRawFpRamLowSplitStore
  ScalarAccessRawFpMemoryEncoding
  ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_split_store_cache_preserved sys h : Prop :=
  forall (raw : bv 32) fetch_txns tlb ic fmt len second walk pa tlb_data,
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let bytes := word_to_le_bytes w (read_freg h src) in
    let ram_after := mem_write_bytes (sys_ram sys) pa (firstn len bytes) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
    scalar_virtual_ranges true va w = [(va, len); second] ->
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
    (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
    (forall walk_high pa_high tlb_high,
      translate_addr_direct cfg cs tlb_data priv AccStore (fst second) walk_high
        (TransOk pa_high tlb_high) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high (snd second) = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high (snd second) pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes ram_after pa_high (skipn len bytes)) ic).

Definition scalar_exact_board_source_raw_fp_split_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  scalar_exact_board_source_raw_fp_split_store_cache_preserved sys h /\
  scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h /\
  exists raw fetch_txns tlb ic fmt len second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let w := scalar_fp_access_width fmt in
    is_aligned va w = false /\
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
    scalar_virtual_ranges true va w = [(va, len); second].

Definition scalar_exact_board_source_raw_fp_split_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_split_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_split_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_split_store_case sys h ->
  sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
    (input_exit_wait i) (input_tick i) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting trace
      (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hcase as (Hwait & Hnone & Hfp & Hram_cache & Hcache &
    raw & fetch_txns & tlb & ic & fmt & len & second &
    Hfetch & Hfetchbus & Hopcode & Hwidth & Halign & Hactive & Hplan).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (w := scalar_fp_access_width fmt).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  assert (Haccess : w = W4 \/ w = W8) by (destruct fmt; auto).
  destruct (scalar_exact_board_translated_first_fp_store_route_total
    cs priv tlb va w len second (sys_ram sys) Haccess Hplan)
    as (walk & result & Hwalk & Hwalkbus & Hroute).
  destruct Hroute as [exc | pa tlb_data Hpma | pa tlb_data Hclint Hreject
    | pa tlb_data Hclint Haccepted
    | pa tlb_data fault Hrange Hdenied
    | pa tlb_data Hrange Hallowed].
  - eapply scalar_exact_board_source_raw_fp_store_first_translation_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, exc, walk.
    exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hwidth (conj Hwalk Hwalkbus))))).
  - eapply scalar_exact_board_source_raw_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    split; [exact Hfetch|]. split; [exact Hfetchbus|].
    split; [exact Hopcode|]. split; [exact Hwidth|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists len, second, pa, walk, tlb_data, None.
    exact (conj Hplan (conj Hwalk (conj Hwalkbus Hpma))).
  - eapply scalar_exact_board_source_raw_fp_first_clint_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt, len, second, pa, walk, tlb_data.
    exact (conj Hfetch (conj Hfetchbus (conj Hopcode (conj Hwidth (conj Halign (conj Hactive
      (conj Hplan (conj Hwalk (conj Hwalkbus (conj Hclint Hreject)))))))))).
  - destruct Haccepted as (Hlen & Hchunk & Hpmp & Hnot_rejected).
    assert (Hnotreject : ~ scalar_clint_native_register_rejected pa (scalar_uniform_width pa len))
      by now rewrite Hchunk.
    destruct (scalar_clint_translated_accepted_first_range cfg cs priv AccStore tlb
      va w len second walk pa tlb_data Hplan Hwalk Hclint Hnotreject) as (Hw8 & _).
    unfold w in Hw8. destruct fmt; [discriminate |].
    subst len.
    eapply scalar_exact_board_source_raw_fp_clint_low_store_source_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [|exact Hcache].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, pa, second, walk, tlb_data.
    split; [exact Hfetch|]. split; [exact Hfetchbus|].
    split; [exact Hopcode|]. split; [exact Hwidth|].
    split; [exact Halign|]. split; [exact Hactive|].
    exact (conj Hplan (conj Hwalk (conj Hchunk (conj Hclint
      (conj Hnot_rejected (conj Hpmp Hwalkbus)))))).
  - eapply scalar_exact_board_source_raw_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    split; [exact Hfetch|]. split; [exact Hfetchbus|].
    split; [exact Hopcode|]. split; [exact Hwidth|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists len, second, pa, walk, tlb_data, (Some fault).
    exact (conj Hplan (conj Hwalk (conj Hwalkbus (conj Hrange Hdenied)))).
  - eapply scalar_exact_board_source_raw_fp_ram_low_split_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    destruct (Hram_cache raw fetch_txns tlb ic fmt len second walk pa tlb_data
      Hfetch Hopcode Hwidth Hplan Hwalk Hrange Hallowed) as (Hlow_cache & Hhigh_cache).
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    split; [exact Hfetch|]. split; [exact Hfetchbus|].
    split; [exact Hopcode|]. split; [exact Hwidth|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists len, second, pa, walk, tlb_data.
    exact (conj Hplan (conj Hwalk (conj Hallowed (conj Hrange (conj Hwalkbus
      (conj Hlow_cache Hhigh_cache)))))).
Qed.

Theorem scalar_exact_board_source_raw_fp_split_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_split_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_split_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
