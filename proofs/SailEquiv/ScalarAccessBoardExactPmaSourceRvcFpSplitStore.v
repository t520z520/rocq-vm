(** * Source-driven dispatch for a misaligned RVC FSD *)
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
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceAdmission
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordTranslationStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstWordPhysicalStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpFirstClintStoreFaultSchedule
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceRoute
  ScalarAccessBoardExactPmaTranslatedFirstW8StoreRoute
  ScalarAccessBoardExactPmaFirstClintW8FragmentClassify
  ScalarAccessBoardExactPmaRvcFpRamLowSplitStoreSourceRoute
  ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_split_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12) len second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va W8 = false /\
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
    scalar_virtual_ranges true va W8 = [(va, len); second] /\
    scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h /\
    (forall walk pa tlb_data,
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let bytes := word_to_le_bytes W8 (read_freg h src) in
      let ram_after := mem_write_bytes (sys_ram sys) pa (firstn len bytes) in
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
        icache_byte_matches_ram (mem_write_bytes ram_after pa_high (skipn len bytes)) ic)).

Definition scalar_exact_board_source_rvc_fp_split_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_split_store_case sys h.

Theorem scalar_exact_board_source_rvc_fp_split_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_split_store_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm & len & second &
    Hfetch & Hfetchbus & Hdecode & Halign & Hactive & Hplan & Hcache & Hram_cache).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  destruct (scalar_exact_board_translated_first_w8_store_route_total
    cs priv tlb va len second (sys_ram sys) Hplan)
    as (walk & result & Hwalk & Hwalkbus & Hroute).
  destruct Hroute as [exc | pa tlb_data Hpma | pa tlb_data Hclint Hreject
    | pa tlb_data Hclint Haccepted
    | pa tlb_data fault Hrange Hdenied
    | pa tlb_data Hrange Hallowed].
  - eapply scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists len, second, walk, exc. exact (conj Hplan (conj Hwalk Hwalkbus)).
  - eapply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists len, second, pa, walk, tlb_data, None.
    exact (conj Hplan (conj Hwalk (conj Hwalkbus Hpma))).
  - eapply scalar_exact_board_source_rvc_fp_first_clint_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_clint_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists len, second, pa, walk, tlb_data.
    exact (conj Hplan (conj Hwalk (conj Hwalkbus (conj Hclint Hreject)))).
  - destruct Haccepted as (Hlen & Hchunk & Hpmp & Hnot_rejected).
    subst len.
    eapply scalar_exact_board_rvc_fp_clint_low_store_source_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [|exact Hcache].
    unfold scalar_exact_board_rvc_fp_clint_low_store_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists 4%nat, second, pa, walk, tlb_data.
    exact (conj Hplan (conj Hwalk (conj Hchunk (conj Hclint (conj Hnot_rejected
      (conj Hpmp Hwalkbus)))))).
  - eapply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists len, second, pa, walk, tlb_data, (Some fault).
    exact (conj Hplan (conj Hwalk (conj Hwalkbus (conj Hrange Hdenied)))).
  - eapply scalar_exact_board_rvc_fp_ram_low_split_store_source_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    destruct (Hram_cache walk pa tlb_data Hwalk Hrange Hallowed) as (Hlow_cache & Hhigh_cache).
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists len, second, pa, walk, tlb_data.
    repeat (first [assumption | progress split]).
Qed.

Theorem scalar_exact_board_source_rvc_fp_split_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_split_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_split_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
