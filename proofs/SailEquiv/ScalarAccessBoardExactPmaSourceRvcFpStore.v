(** * Source-driven dispatch for compressed FSD and FSDSP *)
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
  SailRun SailBridge MacroSchedule ScalarAccessFpStoreExecution
  ScalarAccessBoardExactPmaSourceRvcFpSingletonStore
  ScalarAccessBoardExactPmaSourceRvcFpSplitStore
  ScalarAccessBoardExactPmaRvcClintLowStoreSourceRoute
  ICacheBoundary ScalarAccessAlignedVirtualLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_store_cache_preserved
    sys h tlb ic rs src (imm : bv 12) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let bytes := word_to_le_bytes W8 (read_freg h src) in
  match scalar_virtual_ranges (translation_active cs eff) va W8 with
  | [_] => forall walk pa tlb_data,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 8 = true ->
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa 8 pma_ram_attrs) = None ->
      icache_byte_matches_ram (sys_ram sys) ic ->
      icache_byte_matches_ram (mem_write_bytes (sys_ram sys) pa bytes) ic
  | [(_, len); second] => scalar_exact_board_rvc_fp_clint_low_store_cache_preserved sys h /\
      (forall walk pa tlb_data,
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
          icache_byte_matches_ram (mem_write_bytes ram_after pa_high (skipn len bytes)) ic))
  | _ => True
  end.

Definition scalar_exact_board_source_rvc_fp_store_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    scalar_exact_board_source_rvc_fp_store_cache_preserved sys h tlb ic rs src imm.


Definition scalar_exact_board_source_rvc_fp_store_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_rvc_fp_store_case sys h.

Theorem scalar_exact_board_source_rvc_fp_store_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_store_case sys h ->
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
    (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm &
     Hfetch & Hbus & Hdecode & Hcoherent) Hrun.
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (paged := translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  assert (Hplan : scalar_virtual_ranges paged va W8 = [(va, width_bytes W8)] \/
      paged = true /\ exists len second,
        scalar_virtual_ranges true va W8 = [(va, len); second]).
  { unfold scalar_virtual_ranges.
    destruct paged; [|now left].
    cbn [andb].
    destruct (4096 - bv_unsigned va `mod` 4096 <? Z.of_nat (width_bytes W8));
      [right; split; [reflexivity | eexists; eexists; reflexivity] | now left]. }
  unfold scalar_exact_board_source_rvc_fp_store_cache_preserved in Hcoherent.
  cbv beta zeta in Hcoherent.
  fold va paged in Hcoherent.
  destruct Hplan as [Hsingle | (Hpaged & len & second & Hsplit)].
  - rewrite Hsingle in Hcoherent.
    eapply scalar_exact_board_source_rvc_fp_singleton_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_singleton_store_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    exact (conj Hfetch (conj Hbus (conj Hdecode (conj Hsingle Hcoherent)))).
  - assert (Halign : is_aligned va W8 = false).
    { destruct (is_aligned va W8) eqn:Halign; [|reflexivity].
      rewrite (scalar_virtual_ranges_aligned va W8 true Halign) in Hsplit. discriminate. }
    rewrite Hpaged, Hsplit in Hcoherent.
    eapply scalar_exact_board_source_rvc_fp_split_store_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    unfold scalar_exact_board_source_rvc_fp_split_store_case.
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, len, second.
    exact (conj Hfetch (conj Hbus (conj Hdecode (conj Halign (conj Hpaged (conj Hsplit Hcoherent)))))).
Qed.

Theorem scalar_exact_board_source_rvc_fp_store_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_store_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
