(** * Source-driven 4+4 dispatch for a misaligned RVC FSD *)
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
  ScalarAccessBoardExactPmaTranslatedFirstStoreRoute
  ScalarAccessBoardExactPmaRvcFpRamLowStoreSourceRoute
  ICacheBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(* This is source-side evidence for a real split into two W4 requests.  The
   low word is classified below from its translation and physical route. *)
Definition scalar_exact_board_source_rvc_fp_first_store_4_4_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12) second,
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    is_aligned va W8 = false /\
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h /\
    (forall walk pa tlb_data,
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let bytes := word_to_le_bytes W8 (read_freg h src) in
      let ram_after := mem_write_bytes (sys_ram sys) pa (firstn 4 bytes) in
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
      (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic) /\
      (forall walk_high pa_high tlb_high,
        translate_addr_direct cfg cs tlb_data priv AccStore (fst second) walk_high
          (TransOk pa_high tlb_high) ->
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true ->
        scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high 4 pma_ram_attrs) = None ->
        icache_byte_matches_ram (sys_ram sys) ic ->
        icache_byte_matches_ram (mem_write_bytes ram_after pa_high (skipn 4 bytes)) ic)).

Definition scalar_exact_board_source_rvc_fp_first_store_4_4_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_first_store_4_4_case sys h.

Theorem scalar_exact_board_source_rvc_fp_first_store_4_4_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_first_store_4_4_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm & second &
    Hfetch & Hfetchbus & Hdecode & Halign & Hactive & Hplan & Hcache & Hram_cache).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccStore).
  destruct (scalar_exact_board_translated_first_store_word_route_total
    cs priv tlb va second (sys_ram sys) Hplan)
    as (walk & result & Hwalk & Hwalkbus & Hroute).
  destruct Hroute as [exc | pa tlb_data Hpma | pa tlb_data Hclint Hreject
    | pa tlb_data Hclint Hpmp Hnot_rejected
    | pa tlb_data fault Hlo Hhi Hdenied
    | pa tlb_data Hlo Hhi Hallowed].
  - eapply scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_translation_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists 4%nat, second, walk, exc. exact (conj Hplan (conj Hwalk Hwalkbus)).
  - eapply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists 4%nat, second, pa, walk, tlb_data, None.
    exact (conj Hplan (conj Hwalk (conj Hwalkbus Hpma))).
  - eapply scalar_exact_board_source_rvc_fp_first_clint_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_clint_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists 4%nat, second, pa, walk, tlb_data.
    assert (Hpa4 := scalar_exact_board_first_store_word_pa_aligned
      cs priv tlb va second walk pa tlb_data Hplan Hwalk).
    assert (Hchunk : scalar_uniform_width pa 4 = W4).
    { unfold scalar_uniform_width.
      assert (H8 : (Z.of_nat 4 mod 8 =? 0) = false) by (vm_compute; reflexivity).
      assert (H4 : (Z.of_nat 4 mod 4 =? 0) = true) by (vm_compute; reflexivity).
      assert (Hpa : (bv_unsigned pa mod 4 =? 0) = true) by (apply Z.eqb_eq; exact Hpa4).
      rewrite H8,Hpa,H4. now rewrite andb_false_r. }
    assert (Hodd : scalar_aligned_odd_range pa 4 = false).
    { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
    split; [exact Hplan|]. split; [exact Hwalk|]. split; [exact Hwalkbus|]. split; [exact Hclint|].
    right. split; [exact Hodd|].
    destruct Hreject as [Hdeny | [Hpmp' Hnative]].
    + exists (Some 0%nat). rewrite Hchunk.
      split; [vm_compute; reflexivity|].
      split; [intros j Hj; lia|]. cbn. now rewrite bv_add_Z_0.
    + exists None. rewrite Hchunk.
      split; [vm_compute; reflexivity|]. split.
      * exact Hnative.
      * intros j Hj. change (j < 1)%nat in Hj. assert (j = 0%nat) by lia. subst j.
        cbn. now rewrite bv_add_Z_0.
  - (* Accepted low CLINT word: invoke its source-only continuation directly. *)
    eapply scalar_exact_board_rvc_fp_clint_low_store_source_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split.
    + unfold scalar_exact_board_rvc_fp_clint_low_store_case.
      repeat split; try assumption.
      exists half, fetch_txns, tlb, ic, rs, src, imm.
      repeat split; try assumption.
      exists 4%nat, second, pa, walk, tlb_data.
      assert (Hpa4 := scalar_exact_board_first_store_word_pa_aligned
        cs priv tlb va second walk pa tlb_data Hplan Hwalk).
      assert (Hchunk : scalar_uniform_width pa 4 = W4).
      { unfold scalar_uniform_width.
        assert (H8 : (Z.of_nat 4 mod 8 =? 0) = false) by (vm_compute; reflexivity).
        assert (H4 : (Z.of_nat 4 mod 4 =? 0) = true) by (vm_compute; reflexivity).
        assert (Hpa' : (bv_unsigned pa mod 4 =? 0) = true) by (apply Z.eqb_eq; exact Hpa4).
        rewrite H8,Hpa',H4. now rewrite andb_false_r. }
      exact (conj Hplan (conj Hwalk (conj Hchunk (conj Hclint (conj Hnot_rejected
        (conj Hpmp Hwalkbus)))))).
    + exact Hcache.
  - eapply scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_first_word_physical_store_fault_case.
    repeat split; try assumption.
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    repeat split; try assumption.
    exists 4%nat, second, pa, walk, tlb_data, (Some fault).
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true).
    { apply bool_decide_true. change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x100000000). lia. }
    exact (conj Hplan (conj Hwalk (conj Hwalkbus (conj Hrange Hdenied)))).
  - eapply scalar_exact_board_rvc_fp_ram_low_store_source_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true).
    { apply bool_decide_true.
      change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x100000000). lia. }
    destruct (Hram_cache walk pa tlb_data Hwalk Hrange Hallowed) as (Hlow_cache & Hhigh_cache).
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hfetchbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists second, pa, walk, tlb_data.
    repeat (first [assumption | progress split]).
Qed.

Theorem scalar_exact_board_source_rvc_fp_first_store_4_4_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_first_store_4_4_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_first_store_4_4_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
