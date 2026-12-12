(** * Source replay for a compressed store split after a low RAM write *)
From Stdlib Require Import FunctionalExtensionality Lia List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ICacheBoundary SailScalarPhysicalBus ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  SailMacro SailMacroOutcome SailRun BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowSigHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaRvcClintLowStoreHighClassification
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSource
  ScalarAccessBoardExactPmaRvcFpRamRamStoreSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRvcFpRamLowHighStoreProtectionFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_rvc_fp_ram_low_store_source_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists second pa_low walk_low tlb_mid,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn 4 (word_to_le_bytes W8 (read_freg h src))) in
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
          (forall walk_high pa_high tlb_data,
            translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high
              (TransOk pa_high tlb_data) ->
            sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
            scalar_first_denied
              (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
            icache_byte_matches_ram (sys_ram sys) ic ->
            icache_byte_matches_ram
              (mem_write_bytes ram_after pa_high (skipn 4 (word_to_le_bytes W8 (read_freg h src)))) ic).

Definition scalar_exact_board_rvc_fp_ram_low_store_source_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_rvc_fp_ram_low_store_source_case sys h.

Theorem scalar_exact_board_rvc_fp_ram_low_store_source_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_rvc_fp_ram_low_store_source_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  pose proof (proj2 (proj2 (proj1 Hmachine))) as Hboundary.
  destruct Hcase
    as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Halign & Hactive & second & pa_low
      & walk_low & tlb_mid & Hplan & Hlow & Hallow_low & Hrange_low
      & Hwalk_low & Hpreserve & Hpreserve_high).
  destruct (scalar_paged_w8_first_four_split _ _ Hplan) as (Hsplit & Hsecond).
  subst second.
  set (second := (@add_vec_int 64 (bv_add (read_xreg h rs) (sext64 imm)) 4, 4%nat)) in *.
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low
    (firstn 4 (word_to_le_bytes W8 (read_freg h src)))) in *.
  destruct (scalar_exact_board_translated_high_store_word_route_total
    (hart_csr h) (hart_priv h) tlb_mid (bv_add (read_xreg h rs) (sext64 imm)) second ram_after Hplan) as (walk_high & result & Hhigh & Hwalk_high & Hroute).
  revert Hhigh.
  destruct Hroute as [result Hfault | pa_high tlb_data Hsig Hallow_high
    | pa_high tlb_data Hclint Haccepted Hallow_high | pa_high tlb_data Hram Hchecks Hallow_high];
    intro Hhigh.
  - revert Hhigh Hwalk_high.
    destruct Hfault as [exc | pa_high tlb_data Hpma | pa_high tlb_data Hsig Hdeny
      | pa_high tlb_data Hclint Hreject | pa_high tlb_data fault Hrange Hdeny];
      intros Hhigh Hwalk_high.
    + eapply scalar_exact_board_source_rvc_fp_ram_low_high_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm, 4, pa_low, tlb_mid,
        exc, walk_low, walk_high.
      repeat (first [assumption | progress split]); try lia.
    + eapply scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists 4%nat, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]).
      now left.
    + eapply scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists 4%nat, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]).
      now apply SigHighStoreWordPmpFault.
    + eapply scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]).
    + eapply scalar_exact_board_source_rvc_fp_ram_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
      split; [exact Halign|]. split; [exact Hactive|].
      exists 4%nat, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      repeat (first [assumption | progress split]).
      right. exists fault. exact (conj Hrange Hdeny).
  - eapply (@scalar_exact_board_source_rvc_fp_ram_low_sig_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
  - eapply (@scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
  - eapply (@scalar_exact_board_rvc_fp_ram_ram_store_source_step SailFloatOps);
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, 4, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]); try lia.
    exact (Hpreserve_high walk_high pa_high tlb_data Hhigh Hram Hchecks).
Qed.

Theorem scalar_exact_board_rvc_fp_ram_low_store_source_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_rvc_fp_ram_low_store_source_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_rvc_fp_ram_low_store_source_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
