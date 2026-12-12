(** * Observe C.FLD from RAM, boot ROM or CLINT *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaObservedRoutedFldSchedule ScalarAccessBoardExactPmaTranslatedAlignedClintLoadProvider
  ScalarAccessBoardExactPmaBareSingleMemoryLoadBody ScalarAccessBoardExactPmaBareClintLoadBody
  ScalarAccessBoardExactPmaObservedBareClintFpLoadSchedule
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaTranslatedSingleMemoryLoadBody ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay IrqEquivUpdateFull ClockBridge
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessRvcFpDoublewordMemoryDecode ScalarAccessRvcStackWordMemoryDecode ScalarAccessGeometry ScalarAccessBoardExactPmaTranslatedTwoMemoryRangesBodyWidth
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_translated_memory_fld_input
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
      scalar_virtual_ranges true va W8 = [(va, width_bytes W8)] /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists from_rom pa tlb' walk,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') /\
          scalar_exact_board_memory_read_range from_rom cs eff pa (width_bytes W8) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
            (sys_ram sys) (sys_ram sys)).

Lemma scalar_exact_board_observed_translated_memory_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_translated_memory_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors (fun devices => devices = []) i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hplan & Hpaged & Htranslated).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hfetch)
    as (from_rom & pa & tlb' & walk & Htranslation & Hrange & Hwalk).
  pose proof (scalar_exact_board_translated_single_memory_load_body
    from_rom (set_icache (set_tlb h tlb) ic) sys W8
    (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) (rvc_reg (bv_extract 7 3 half))
    pa walk tlb' Hplan Hpaged Htranslation Hrange Hsingle Hwalk Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (_ & reads & _ & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  exact (conj Hdevices Hrest).
Qed.

Theorem scalar_exact_board_observed_translated_memory_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_memory_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    (fun devices => devices = []) i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_translated_memory_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.

Definition scalar_exact_board_observed_bare_memory_fld_input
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
      translation_active cs eff = false /\
      exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff va (width_bytes W8).

Lemma scalar_exact_board_observed_bare_memory_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_bare_memory_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors (fun devices => devices = []) i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hbare & from_rom & Hrange).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  pose proof (scalar_exact_board_bare_single_memory_load_body
    from_rom (set_icache (set_tlb h tlb) ic) sys W8
    (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) (rvc_reg (bv_extract 7 3 half))
    Hbare Hrange Hsingle Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (_ & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  exact (conj Hdevices Hrest).
Qed.

Theorem scalar_exact_board_observed_bare_memory_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_bare_memory_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    (fun devices => devices = []) i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_bare_memory_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.

Definition scalar_exact_board_observed_bare_clint_fld_input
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
      scalar_clint_window va (width_bytes_Z W8) /\
      ~ scalar_clint_native_register_rejected va W8 /\
      is_aligned va W8 = true /\
      translation_active cs eff = false /\
      pmp_check (csr_pmp cs) eff va W8 AccLoad = true.

Lemma scalar_exact_board_observed_bare_clint_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_bare_clint_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors scalar_exact_board_clint_fp_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hwindow & Haccept & Halign & Hbare & Hallow).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  pose proof (scalar_exact_board_bare_clint_aligned_load_body
    (set_icache (set_tlb h tlb) ic) sys W8
    (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) (rvc_reg (bv_extract 7 3 half))
    Hwindow Haccept Halign Hbare Hallow Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (value & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [eexists _, Fp64, value; exact (conj Hwindow Hdevices) | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_bare_clint_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_bare_clint_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_fp_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_bare_clint_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.

Definition scalar_exact_board_observed_translated_clint_fld_input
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
      is_aligned va W8 = true /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists pa tlb' walk,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk (TransOk pa tlb') /\
          scalar_clint_window pa (width_bytes_Z W8) /\
          ~ scalar_clint_native_register_rejected pa W8 /\
          pmp_check (csr_pmp cs) eff pa W8 AccLoad = true /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
            (sys_ram sys) (sys_ram sys)).

Lemma scalar_exact_board_observed_translated_clint_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_translated_clint_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors scalar_exact_board_clint_fp_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Halign & Hpaged & Htranslated).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hfetch)
    as (pa & tlb' & walk & Htranslation & Hwindow & Haccept & Hallow & Hwalk).
  pose proof (scalar_exact_board_translated_aligned_clint_load_provider
    (set_icache (set_tlb h tlb) ic) sys W8
    (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) (rvc_reg (bv_extract 7 3 half))
    pa walk tlb' Hwindow Haccept Halign Hpaged Htranslation Hallow Hsingle Hwalk Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (value & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [eexists _, Fp64, value; exact (conj Hwindow Hdevices) | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_translated_clint_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_clint_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_fp_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_translated_clint_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.

Definition scalar_exact_board_observed_translated_two_memory_fld_input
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
      exists len second, scalar_virtual_ranges true va W8 = [(va, len); second] /\
      translation_active cs eff = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists from_rom_low from_rom_high pa_low pa_high tlb_mid tlb' walk_low walk_high,
          translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk_low (TransOk pa_low tlb_mid) /\
          scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccLoad (fst second) walk_high (TransOk pa_high tlb') /\
          scalar_exact_board_memory_read_range from_rom_high cs eff pa_high (snd second) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low
            (sys_ram sys) (sys_ram sys) /\
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high
            (sys_ram sys) (sys_ram sys)).

Lemma scalar_exact_board_observed_translated_two_memory_fld_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_translated_two_memory_fld_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors (fun devices => devices = []) i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
  exists info. split; [exact Htyped|]. split; [exact Hcompressed|].
  intros half Hbits.
  destruct (Hdecoded half Hbits) as (Hq & Hf & Hfp & Hmis & len & second & Hplan & Hpaged & Htranslated).
  refine (conj Hq (conj Hf (conj Hfp _))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  destruct (Htranslated fetch_txns tlb ic fetched t_fetch Hfetch)
    as (from_rom_low & from_rom_high & pa_low & pa_high & tlb_mid & tlb' & walk_low & walk_high &
      Hsrc_low & Hallow_low & Hsrc_high & Hallow_high & Hwalk_low & Hwalk_high).
  set (imm := bv_zero_extend 12
    (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))) in *.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb tlb_mid
    (bv_add (read_xreg h (rvc_reg (bv_extract 7 3 half))) (sext64 imm)) pa_low AccLoad walk_low sys
    Hsingle Hsrc_low Hwalk_low) as Hroute_low.
  pose proof (scalar_exact_board_data_walk_routes (hart_csr h) (hart_priv h) tlb_mid tlb'
    (fst second) pa_high AccLoad walk_high sys Hsingle Hsrc_high Hwalk_high) as Hroute_high.
  pose proof (scalar_exact_board_translated_two_memory_ranges_body_width from_rom_low from_rom_high
    (set_icache (set_tlb h tlb) ic) sys imm (rvc_reg (bv_extract 7 3 half)) pa_low pa_high W8 len second walk_low walk_high tlb_mid tlb'
    Hmis Hpaged Hplan Hsrc_low Hallow_low Hsrc_high Hallow_high Hsingle
    Hwalk_low Hwalk_high Hroute_low Hroute_high Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb'.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (reads_low & reads_high & _ & Hdata & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  exact (conj Hdevices Hrest).
Qed.

Theorem scalar_exact_board_observed_translated_two_memory_fld_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_translated_two_memory_fld_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fld_source_matcher initial_ram disk sectors
    (fun devices => devices = []) i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_translated_two_memory_fld_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.
