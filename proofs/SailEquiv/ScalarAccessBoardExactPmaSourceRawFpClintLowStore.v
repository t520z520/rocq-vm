(** * Source replay for a raw FSD split after a low CLINT write *)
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
  ScalarAccessRawFpMemoryEncoding ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedHighSigGeometry
  ScalarAccessBoardExactPmaSourceRawFpClintLowHighStoreTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowHighStoreProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowSigHighStorePmpFaultSchedule
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ICacheBoundary SailScalarPhysicalBus ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaSourceRawFpClintLowSigHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowClintHighStoreSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawFpClintLowRamHighStoreSuccessSchedule.

From stdpp Require Import gmap.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
Import ListNotations.
Open Scope Z_scope.

Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_clint_low_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw txns tlb ic pa_low second walk_low tlb_mid,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
    let rs := bv_extract 15 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
    scalar_uniform_width pa_low 4%nat = W4 /\
    scalar_clint_window pa_low 4 /\
    ~ scalar_clint_native_register_rejected pa_low W4 /\
    pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h : Prop :=
  forall (raw : bv 32) fetch_txns ic second tlb walk_low pa_low tlb_mid walk_high pa_high tlb_data,
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 ->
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

Definition scalar_exact_board_source_raw_fp_clint_low_store_source_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_clint_low_store_case sys h /\
    scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h.

Theorem scalar_exact_board_source_raw_fp_clint_low_store_source_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  (scalar_exact_board_source_raw_fp_clint_low_store_case sys h /\
    scalar_exact_board_source_raw_fp_clint_low_store_cache_preserved sys h) ->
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
  destruct Hcase as
    ((Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & pa_low & second & walk_low & tlb_mid &
      Hfetch & Hbus & Hopcode & Hfmt & Halign & Hactive & Hplan &
      Hlow & Hwidth & Hwindow & Haccept & Hallow_low & Hwalk_low) & Hpreserve).
  set (va := bv_add (read_xreg h (bv_extract 15 5 raw))
    (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)))).
  destruct (scalar_exact_board_translated_high_store_word_route_total
    (hart_csr h) (hart_priv h) tlb_mid va second (sys_ram sys) Hplan)
    as (walk_high & result & Hhigh & Hwalk_high & Hroute).
  assert (Hfixed_tick : input_tick i = (fun _ => true)).
  { apply functional_extensionality. exact Htick. }
  revert Hhigh.
  destruct Hroute as [result Hfault | pa_high tlb_data Hsig Hallow_high
    | pa_high tlb_data Hclint Haccepted Hallow_high | pa_high tlb_data Hram Hchecks Hallow_high];
    intro Hhigh.
  - revert Hhigh.
    destruct Hfault as [exc | pa_high tlb_data Hpma | pa_high tlb_data Hsig Hdenied
      | pa_high tlb_data Hclint Hreject | pa_high tlb_data fault Hram Hdenied]; intro Hhigh.
    + eapply scalar_exact_board_source_raw_fp_clint_low_high_store_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, walk_low, walk_high, tlb_mid, exc.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
      split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
      split; [exact Hhigh|].
      exact (conj Hwalk_low Hwalk_high).
    + eapply scalar_exact_board_source_raw_fp_clint_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
      split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
      split; [exact Hhigh|]. split; [exact (or_introl Hpma)|].
      exact (conj Hwalk_low Hwalk_high).
    + assert (Haddr : pa_high = scalar_board_sig_version_write_pa_focused).
      { exact (scalar_exact_board_translated_high_sig_version_address
          cfg (hart_csr h) tlb_mid (hart_priv h) AccStore va 4%nat second walk_high pa_high tlb_data
          Hplan Hhigh Hsig). }
      subst pa_high.
      eapply scalar_exact_board_source_raw_fp_clint_low_sig_high_store_pmp_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, walk_low, walk_high, tlb_mid, tlb_data.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
      split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
      split; [exact Hhigh|]. split; [exact Hdenied|].
      exact (conj Hwalk_low Hwalk_high).
    + eapply scalar_exact_board_source_raw_fp_clint_low_clint_high_store_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
      split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
      split; [exact Hhigh|]. split; [exact Hclint|]. split; [exact Hreject|].
      exact (conj Hwalk_low Hwalk_high).
    + eapply scalar_exact_board_source_raw_fp_clint_low_high_store_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
      exists raw, fetch_txns, tlb, ic, pa_low, second, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
      split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
      split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
      split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
      split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
      split; [exact Hhigh|]. split; [exact (or_intror (ex_intro _ fault (conj Hdenied Hram)))|].
      exact (conj Hwalk_low Hwalk_high).
  - eapply (@scalar_exact_board_source_raw_fp_clint_low_sig_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | exact Hfixed_tick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
    split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
    split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
    split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
    split; [exact Hhigh|]. split; [exact Hsig|]. split; [exact Hallow_high|].
    exact (conj Hwalk_low Hwalk_high).
  - eapply (@scalar_exact_board_source_raw_fp_clint_low_clint_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | exact Hfixed_tick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
    split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
    split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
    split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
    split; [exact Hhigh|]. split; [exact Hclint|]. split; [exact Haccepted|].
    split; [exact Hallow_high|].
    exact (conj Hwalk_low Hwalk_high).
  - eapply (@scalar_exact_board_source_raw_fp_clint_low_ram_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | exact Hfixed_tick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists raw, fetch_txns, tlb, ic, second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hopcode|].
    split; [exact Hfmt|]. split; [exact Halign|]. split; [exact Hactive|].
    split; [exact Hplan|]. split; [exact Hlow|]. split; [exact Hwidth|].
    split; [exact Hwindow|]. split; [exact Haccept|]. split; [exact Hallow_low|].
    split; [exact Hhigh|]. split; [exact Hchecks|]. split; [exact Hram|].
    split; [exact Hallow_high|].
    split; [exact Hwalk_low|]. split; [exact Hwalk_high|].
    apply (Hpreserve raw fetch_txns ic second tlb walk_low pa_low tlb_mid walk_high pa_high tlb_data
      Hfetch Hopcode Hfmt Hplan Hlow Hwindow Hhigh Hram Hchecks Hallow_high).
    exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic (sys_ram sys)
      ltac:(clear; lia) (proj1 (proj2 (proj1 Hmachine))) Hfetch Hbus)).
Qed.

Theorem scalar_exact_board_source_raw_fp_clint_low_store_source_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_clint_low_store_source_input.
Proof.
  intros i sys h s waiting final mem_final trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_clint_low_store_source_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
