(** * Observe naturally aligned FP loads from CLINT without data translation *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import MemComposition SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism BoundaryOutcomeAgreement MacroSchedule SeqMacroOutcome
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardControls ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

From RocqVMProofs.SailEquiv Require Import ScalarAccessRawFpMemoryEncoding ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaObservedFpRoutedLoadSchedule
  ScalarAccessBoardExactPmaBareClintLoadBody
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_bare_clint_fp_load_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info (raw : word32) fmt,
      let w := scalar_fp_access_width fmt in
      let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)) in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i)
          waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      fp_enabled cs = true /\
      scalar_clint_window va (width_bytes_Z w) /\
      ~ scalar_clint_native_register_rejected va w /\
      is_aligned va w = true /\
      translation_active cs eff = false /\
      pmp_check (csr_pmp cs) eff va w AccLoad = true.

Definition scalar_exact_board_clint_fp_read (devices : list BusTxn) : Prop :=
  exists pa fmt value, scalar_clint_window pa (width_bytes_Z (scalar_fp_access_width fmt)) /\
    devices = [(BusLoad pa (scalar_fp_access_width fmt) RData, BusOk value)].

Lemma scalar_exact_board_observed_bare_clint_fp_load_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_bare_clint_fp_load_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fp_load_success_input
    initial_ram disk sectors scalar_exact_board_clint_fp_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & raw & fmt & Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfp &
      Hwindow & Haccept & Halign & Hbare & Hallow).
  exists info, raw, fmt.
  refine (conj Htyped (conj Hcompressed (conj Hraw (conj Hopcode (conj Hwidth (conj Hfp _)))))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  pose proof (scalar_exact_board_bare_clint_aligned_load_body
    (set_icache (set_tlb h tlb) ic) sys (scalar_fp_access_width fmt)
    (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    Hwindow Haccept Halign Hbare Hallow Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (value & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [eexists _, fmt, value; exact (conj Hwindow Hdevices) | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_bare_clint_fp_load_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_bare_clint_fp_load_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fp_load_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_fp_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_bare_clint_fp_load_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.

From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessRvcStackWordMemoryDecode.
From SailStdpp Require Import MachineWord.

Definition scalar_exact_board_observed_bare_clint_fldsp_input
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
      let imm := bv_zero_extend 12 (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) (Z_to_bv 3 0)) in
      let va := bv_add (read_xreg h rvc_x2) (sext64 imm) in
      bv_extract 0 2 half = Z_to_bv 2 2 /\
      bv_extract 13 3 half = Z_to_bv 3 1 /\
      fp_enabled cs = true /\
      scalar_clint_window va (width_bytes_Z W8) /\
      ~ scalar_clint_native_register_rejected va W8 /\
      is_aligned va W8 = true /\
      translation_active cs eff = false /\
      pmp_check (csr_pmp cs) eff va W8 AccLoad = true.

Lemma scalar_exact_board_observed_bare_clint_fldsp_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_bare_clint_fldsp_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fldsp_success_input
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
    (bv_zero_extend 12 (@concat_vec 6 3 (rvc_fp_doubleword_stack_uimm half) (Z_to_bv 3 0))) rvc_x2
    Hwindow Haccept Halign Hbare Hallow Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & (value & Hdevices) & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [eexists _, Fp64, value; exact (conj Hwindow Hdevices) | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_bare_clint_fldsp_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_bare_clint_fldsp_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fldsp_source_matcher initial_ram disk sectors
    scalar_exact_board_clint_fp_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_bare_clint_fldsp_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.
