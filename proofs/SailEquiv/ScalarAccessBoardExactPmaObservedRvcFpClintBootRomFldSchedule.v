(** * Observe compressed FLD split loads from translated CLINT and boot ROM *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaObservedFpRoutedLoadSchedule
  ScalarAccessBoardExactPmaClintTranslatedSplitLoadHighBootRomSetup
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaTranslatedHighBootRomGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaObservedRoutedFldSchedule ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay IrqEquivUpdateFull ClockBridge
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessRvcFpDoublewordMemoryDecode ScalarAccessRvcStackWordMemoryDecode ScalarAccessGeometry.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_clint_boot_rom_word_reads (devices : list BusTxn) : Prop :=
  exists pa value, scalar_clint_window pa 4 /\
    devices = [(BusLoad pa W4 RData, BusOk value)].

Definition scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i)
          waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      forall (half : word16), ST.instr_info_instbits info = bv_zero_extend 32 half ->
      let imm := bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0)) in
      let va := bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) (sext64 imm) in
      bv_extract 0 2 half = Z_to_bv 2 0 /\
      bv_extract 13 3 half = Z_to_bv 3 1 /\
      fp_enabled cs = true /\
      is_aligned va W8 = false /\
      exists second, scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      fst second = @add_vec_int 64 va 4 /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa_low tlb_mid pa_high tlb' walk_low walk_high,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) /\
          scalar_uniform_width pa_low 4%nat = W4 /\
          scalar_clint_window pa_low 4 /\
          ~ scalar_clint_native_register_rejected pa_low W4 /\
          pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high (TransOk pa_high tlb') /\
          sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa_high 4 = true /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Lemma scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors scalar_exact_board_clint_boot_rom_word_reads i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hmis & second & Hplan & Hfaultva & Hpaged & Htranslated).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hfetch)
    as (pa_low & tlb_mid & pa_high & tlb' & walk_low & walk_high &
      Hsrc_low & Hwidth_low & Hwindow & Haccept & Hallow_low & Hsrc_high & Hrange_high & Hallow_high & Hwalk_low & Hwalk_high).
  pose proof (scalar_exact_board_translated_high_boot_rom_address cfg (hart_csr h) tlb_mid
    (hart_priv h) AccLoad
    (bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half)))
      (sext64 (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0)))))
    4%nat second walk_high pa_high tlb' Hplan Hsrc_high Hrange_high) as Hpa_high.
  subst pa_high.
  set (imm := bv_zero_extend 12
    (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) in *.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb tlb_mid
    (bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) (sext64 imm)) pa_low AccLoad walk_low sys
    Hsingle Hsrc_low Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb_mid tlb'
    (fst second) scalar_boot_rom_load_pa AccLoad walk_high sys Hsingle Hsrc_high Hwalk_high)
    as Hroute_high.
  pose proof (scalar_exact_board_clint_translated_high_boot_rom_word_pair_body
    (set_icache (set_tlb h tlb) ic) sys imm (rvc_reg (bv_extract 7 3 half))
    pa_low second walk_low walk_high tlb_mid tlb'
    Hmis Hpaged Hplan Hsrc_low Hwidth_low Hwindow Haccept Hallow_low Hsrc_high Hallow_high
    Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (value & _ & _ & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  exact (conj (ex_intro _ pa_low (ex_intro _ value (conj Hwindow Hdevices))) Hrest).
Qed.

Theorem scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_boot_rom_word_reads i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_rvc_fp_clint_boot_rom_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.
