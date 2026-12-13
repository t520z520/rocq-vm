(** * Source replay for a compressed store split after a low CLINT write *)
From Stdlib Require Import FunctionalExtensionality Lia List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.ISA Require Import Decode Ast.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain SailMacro SailMacroOutcome SailRun BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaRvcClintLowStoreHighClassification
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceAdmission
  ScalarAccessBoardExactPmaSourceRvcFpClintLowHighStoreFaultSchedule
  ScalarAccessBoardExactPmaClassifiedRvcFpClintLowHighStoreFaultSchedule
  ICacheBoundary SailScalarPhysicalBus ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaObservedRvcFpClintLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaObservedRvcFpClintLowRamHighStoreSuccessSchedule.

Open Scope Z_scope.

Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h : Prop :=
  forall half fetch_txns ic rs src (imm : bv 12) second tlb walk_low pa_low tlb_mid walk_high pa_high tlb_data,
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
    scalar_virtual_ranges true va W8 = ((va, 4%nat) :: second :: nil)%list ->
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
    scalar_clint_window pa_low 4 ->
    translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high
      (TransOk pa_high tlb_data) ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
    pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
    icache_byte_matches_ram (sys_ram sys) ic ->
    icache_byte_matches_ram
      (mem_write_bytes (sys_ram sys) pa_high (skipn 4 (word_to_le_bytes W8 (read_freg h src)))) ic.

Definition scalar_exact_board_rvc_fp_clint_low_store_source_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_rvc_fp_clint_low_store_case sys h /\
    scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h.

Theorem scalar_exact_board_rvc_fp_clint_low_store_source_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  (scalar_exact_board_rvc_fp_clint_low_store_case sys h /\
    scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h) ->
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
    as ((Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Halign & Hactive
      & len & second & pa_low & walk_low & tlb_mid & Hplan & Hlow & Hwidth & Hwindow & Haccept & Hallow_low & Hwalk_low) & Hpreserve).
  destruct (scalar_exact_board_accepted_low_clint_store_high_word_route_total
    _ _ _ _ _ _ _ _ _ (sys_ram sys) Hplan Hlow Hwidth Hwindow Haccept)
    as (Hlen & _ & walk_high & result & Hhigh & Hwalk_high & Hroute).
  subst len.
  revert Hhigh.
  destruct Hroute as [result Hfault | pa_high tlb_data Hsig Hallow_high
    | pa_high tlb_data Hclint Haccepted Hallow_high | pa_high tlb_data Hram Hchecks Hallow_high];
    intro Hhigh.
  - eapply scalar_exact_board_source_rvc_fp_clint_low_high_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    apply (scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_addressed_case
      sys h s Hboundary).
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists second, pa_low, walk_low, walk_high, tlb_mid, result.
    exact (conj Hplan (conj Hlow (conj Hwidth (conj Hwindow (conj Haccept
      (conj Hallow_low (conj Hhigh (conj Hfault (conj Hwalk_low Hwalk_high))))))))).
  - eapply (@scalar_exact_board_source_rvc_fp_clint_low_sig_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    exact (conj Hfetch (conj Hbus (conj Hdecode (conj Halign (conj Hactive
      (conj Hplan (conj Hlow (conj Hwidth (conj Hwindow (conj Haccept
      (conj Hallow_low (conj Hhigh (conj Hsig (conj Hallow_high
      (conj Hwalk_low Hwalk_high))))))))))))))).
  - eapply (@scalar_exact_board_source_rvc_fp_clint_low_clint_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
  - eapply (@scalar_exact_board_observed_rvc_fp_clint_low_ram_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    assert (Hfetch_coh : icache_byte_matches_ram (sys_ram sys) ic).
    { exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(clear; lia) (proj1 (proj2 (proj1 Hmachine))) Hfetch Hbus)). }
    pose proof (Hpreserve half fetch_txns ic rs src imm second tlb walk_low pa_low tlb_mid walk_high pa_high tlb_data
      Hfetch Hdecode Hplan Hlow Hwindow Hhigh Hram Hchecks Hallow_high Hfetch_coh) as Hram_coh.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
Qed.

Theorem scalar_exact_board_rvc_fp_clint_low_store_source_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_rvc_fp_clint_low_store_source_input.
Proof.
  intros i sys h s waiting final mem_final trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_rvc_fp_clint_low_store_source_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
