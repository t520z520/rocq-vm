(** * Source-driven dispatch for raw FLW and FLD *)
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
  ScalarAccessBoardExactPmaSourceRawFpAlignedLoad
  ScalarAccessBoardExactPmaSourceRawFpSingletonMisalignedLoad
  ScalarAccessBoardExactPmaSourceRawFpSplitLoad
  ScalarAccessBoardExactPmaSourceRawFpMemoryDisabled
  ScalarAccessRawFpMemoryEncoding ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_load_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt.

Definition scalar_exact_board_source_raw_fp_load_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_load_case sys h.

Theorem scalar_exact_board_source_raw_fp_load_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_load_case sys h ->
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
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & fmt & Hfetch & Hbus & Hopcode & Hwidth) Hrun.
  destruct (fp_enabled (hart_csr h)) eqn:Hfp.
  2: {
    eapply scalar_exact_board_source_raw_fp_memory_disabled_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_memory_disabled_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj (or_introl Hopcode) Hwidth))). }
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (w := scalar_fp_access_width fmt).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (paged := translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  destruct (is_aligned va w) eqn:Halign.
  - eapply scalar_exact_board_source_raw_fp_aligned_load_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_raw_fp_aligned_load_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, fmt.
    exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth Halign)))).
  - assert (Hplan : scalar_virtual_ranges paged va w = [(va, width_bytes w)] \/
      paged = true /\ exists len second,
        scalar_virtual_ranges true va w = [(va, len); second]).
    { unfold scalar_virtual_ranges.
      destruct paged; [|now left].
      cbn [andb].
      destruct (4096 - bv_unsigned va `mod` 4096 <? Z.of_nat (width_bytes w));
        [right; split; [reflexivity | eexists; eexists; reflexivity] | now left]. }
    destruct Hplan as [Hsingle | (Hpaged & len & second & Hsplit)].
    + eapply scalar_exact_board_source_raw_fp_singleton_misaligned_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_singleton_misaligned_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Halign Hsingle))))).
    + eapply scalar_exact_board_source_raw_fp_split_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      unfold scalar_exact_board_source_raw_fp_split_load_case.
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, fmt, len, second.
      exact (conj Hfetch (conj Hbus (conj Hopcode (conj Hwidth (conj Hpaged Hsplit))))).
Qed.

Theorem scalar_exact_board_source_raw_fp_load_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_load_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_load_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
