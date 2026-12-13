(** * Observe compressed FP loads with a memory low word and a CLINT high word *)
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
  ScalarAccessBoardExactPmaTranslatedRamLowClintHighLoadSetup
  ScalarAccessBoardExactPmaTranslatedRomLowClintHighLoadSetup
  ScalarAccessBoardExactPmaObservedRvcFpClintRamFldSchedule
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody ScalarAccessSourceBoardMacro
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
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

Local Definition fp_load_imm (stack : bool) (half : word16) : bv 12 :=
  if stack
  then bv_zero_extend 12 (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) (Z_to_bv 3 0))
  else bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0)).

Local Definition fp_load_base (stack : bool) (half : word16) : reg_id :=
  if stack then rvc_x2 else rvc_reg (bv_extract 7 3 half).

Local Definition fp_load_quadrant (stack : bool) : bv 2 :=
  if stack then Z_to_bv 2 2 else Z_to_bv 2 0.

Definition scalar_exact_board_observed_rvc_fp_memory_clint_load_input
    `{FloatOps} initial_ram disk sectors stack i s mem : Prop :=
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
      let imm := fp_load_imm stack half in
      let va := bv_add (read_xreg h (fp_load_base stack half)) (sext64 imm) in
      bv_extract 0 2 half = fp_load_quadrant stack /\
      bv_extract 13 3 half = Z_to_bv 3 1 /\
      fp_enabled cs = true /\
      is_aligned va W8 = false /\
      exists second, scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa_low pa_high tlb_mid tlb' walk_low walk_high,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) /\
          ((scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low 4 pma_ram_attrs) = None /\
            sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true) \/
           (pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
            0x1000 <= bv_unsigned pa_low /\ bv_unsigned pa_low + 4 <= 0x2000)) /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high (TransOk pa_high tlb') /\
          scalar_clint_window pa_high 4 /\
          ~ scalar_clint_native_register_rejected pa_high W4 /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Lemma scalar_exact_board_observed_rvc_fp_memory_clint_load_provider
    `{FloatOps} initial_ram disk sectors stack i s mem :
  scalar_exact_board_observed_rvc_fp_memory_clint_load_input initial_ram disk sectors stack i s mem ->
  (if stack then scalar_exact_board_observed_routed_fldsp_success_input
    else scalar_exact_board_observed_routed_fld_success_input)
    initial_ram disk sectors scalar_exact_board_clint_word_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  enough (Hcommon : input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
    forall sys h waiting final final_mem trace,
      mem = board_memory sys ->
      scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
      sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
        s mem waiting final final_mem trace ->
      exists info,
        sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
          s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i)
            waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
        ST.instr_info_compressed info = true /\
        forall (half : word16), ST.instr_info_instbits info = bv_zero_extend 32 half ->
        bv_extract 0 2 half = fp_load_quadrant stack /\
        bv_extract 13 3 half = Z_to_bv 3 1 /\
        fp_enabled (hart_csr h) = true /\
        (forall fetch_txns tlb ic fetched t_fetch,
          scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
            (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
            (ST.F_RVC half) tlb fetched t_fetch ->
          scalar_source_single_hart sys ->
          hart_scalar_paging_profile h ->
          hart_satp_mode_legal h ->
          scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
          sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
          exists tlb',
            scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb) ic)
              W8 (fp_load_imm stack half) (fp_load_base stack half) tlb'
              (fun _ _ devices => scalar_exact_board_clint_word_read devices)))
    by (destruct stack; exact Hcommon).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hmis & second & Hplan & Hpaged & Htranslated).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hfetch)
    as (pa_low & pa_high & tlb_mid & tlb' & walk_low & walk_high &
      Hsrc_low & Hmemory & Hsrc_high & Hwindow_high & Haccept_high & Hallow_high &
      Hwalk_low & Hwalk_high).
  pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
    Hsingle Hsrc_high Hwalk_high) as Hroute_high.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct Hmemory as [[Hallow_low Hrange_low] | (Hallow_low & Hlo_low & Hhi_low)].
  - pose proof (scalar_exact_board_translated_ram_low_clint_high_word_pair_body
      (set_icache (set_tlb h tlb) ic) sys (fp_load_imm stack half) (fp_load_base stack half)
      pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hpaged Hplan Hsrc_low Hallow_low Hrange_low Hsingle Hsrc_high
      Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hroute_high
      Hpaging Hsatp Hstatus Hlegal) as Hbody.
    destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
      as (translated & bytes & txns & devices & ti & ta & tr & (_ & vhigh & _ & _ & Hdevices) & Hrest).
    exists translated, bytes, txns, devices, ti, ta, tr.
    split; [exists pa_high, vhigh; exact (conj Hwindow_high Hdevices)|exact Hrest].
  - pose proof (scalar_exact_board_translated_rom_low_clint_high_word_pair_body
      (set_icache (set_tlb h tlb) ic) sys (fp_load_imm stack half) (fp_load_base stack half)
      pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hpaged Hplan Hsrc_low Hallow_low Hlo_low Hhi_low Hsingle Hsrc_high
      Hwindow_high Haccept_high Hallow_high Hwalk_low Hwalk_high Hroute_high
      Hpaging Hsatp Hstatus Hlegal) as Hbody.
    destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
      as (translated & bytes & txns & devices & ti & ta & tr & (_ & vhigh & _ & _ & Hdevices) & Hrest).
    exists translated, bytes, txns, devices, ti, ta, tr.
    split; [exists pa_high, vhigh; exact (conj Hwindow_high Hdevices)|exact Hrest].
Qed.

Theorem scalar_exact_board_observed_rvc_fp_memory_clint_load_source_matcher
    `{FloatOps} initial_ram disk sectors stack :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_rvc_fp_memory_clint_load_input initial_ram disk sectors stack).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  pose proof (scalar_exact_board_observed_rvc_fp_memory_clint_load_provider
    initial_ram disk sectors stack i s (board_memory sys) Hadmit) as Hroute.
  destruct stack.
  - exact (scalar_exact_board_observed_routed_fldsp_source_matcher initial_ram disk sectors
      scalar_exact_board_clint_word_read i sys h s waiting final final_mem trace Hboundary Hroute Hrun).
  - exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
      scalar_exact_board_clint_word_read i sys h s waiting final final_mem trace Hboundary Hroute Hrun).
Qed.
