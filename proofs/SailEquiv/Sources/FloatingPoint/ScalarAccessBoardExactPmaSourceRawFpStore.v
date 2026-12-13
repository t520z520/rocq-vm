(** * Source-driven dispatch for raw FSW and FSD *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBoundary
  SailPhysicalBus SailScalarPhysicalBus SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailRun SailBridge MacroSchedule ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaSourceRawFpAlignedStore
  ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedStore
  ScalarAccessBoardExactPmaSourceRawFpSplitStore
  ScalarAccessBoardExactPmaSourceRawFpMemoryDisabled
  ScalarAccessRawFpMemoryEncoding ScalarAccessSourceBoardMacro ScalarAccessFpStoreExecution
  ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaStorePmaCases ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawFpClintLowStore ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let w := scalar_fp_access_width fmt in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    (forall walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes (sys_ram sys) pa
        (word_to_le_bytes w (read_freg h src))) ic) /\
    scalar_exact_board_source_raw_fp_split_store_cache_preserved sys h /\
    scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h.

Definition scalar_exact_board_source_raw_fp_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_store_case sys h.

Theorem scalar_exact_board_source_raw_fp_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_store_case sys h ->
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
  intros Hmachine Hexit Htick
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & fmt & Hfetch & Hbus & Hopcode & Hwidth & Hram & Hsplit_ram & Hsplit_clint) Hrun.
  destruct (fp_enabled (hart_csr h)) eqn:Hfp.
  2: {
    eapply scalar_exact_board_source_raw_fp_memory_disabled_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_memory_disabled_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj (or_intror Hopcode) Hwidth))). }
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (paged := translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  destruct (is_aligned va w) eqn:Halign.
  - eapply scalar_exact_board_source_raw_fp_aligned_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_aligned_store_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign Hram))))).
  - assert (Hplan : scalar_virtual_ranges paged va w = [(va, width_bytes w)] \/
      paged = true /\ exists len second,
        scalar_virtual_ranges true va w = [(va, len); second]).
    { unfold scalar_virtual_ranges.
      destruct paged; [|now left].
      cbn [andb].
      destruct (4096 - bv_unsigned va `mod` 4096 <? Z.of_nat (width_bytes w));
        [right; split; [reflexivity | eexists; eexists; reflexivity] | now left]. }
    destruct Hplan as [Hsingle | (Hpaged & len & second & Hsplit)].
    + eapply scalar_exact_board_source_raw_fp_singleton_misaligned_store_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_singleton_misaligned_store_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign (conj Hsingle Hram)))))).
    + eapply scalar_exact_board_source_raw_fp_split_store_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_split_store_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      split; [exact Hsplit_ram|]. split; [exact Hsplit_clint|].
      exists raw, fetch_txns, tlb, ic, fmt, len, second.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign (conj Hpaged Hsplit)))))).
Qed.

Theorem scalar_exact_board_source_raw_fp_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
