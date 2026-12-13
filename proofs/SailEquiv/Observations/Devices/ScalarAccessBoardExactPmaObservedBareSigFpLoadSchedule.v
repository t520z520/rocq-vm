(** * Observe FP word loads from SIG version or platform without data translation *)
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
  ScalarAccessBoardExactPmaBareSigWordLoadBody
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_bare_sig_fp_load_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info (raw : word32) platform,
      let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)) in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i)
          waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp32 /\
      fp_enabled cs = true /\
      va = scalar_bare_sig_word_pa platform /\
      translation_active cs eff = false /\
      pmp_check (csr_pmp cs) eff va W4 AccLoad = true.

Definition scalar_exact_board_sig_fp_read (devices : list BusTxn) : Prop :=
  exists platform, devices = [(BusLoad (scalar_bare_sig_word_pa platform) W4 RData,
    BusOk (scalar_bare_sig_word_value platform))].

Lemma scalar_exact_board_observed_bare_sig_fp_load_provider
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_bare_sig_fp_load_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_routed_fp_load_success_input
    initial_ram disk sectors scalar_exact_board_sig_fp_read i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit | split; [exact Htick |]].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (info & raw & platform & Htyped & Hcompressed & Hraw & Hopcode & Hwidth & Hfp &
      Hva & Hbare & Hallow).
  exists info, raw, Fp32.
  refine (conj Htyped (conj Hcompressed (conj Hraw (conj Hopcode (conj Hwidth (conj Hfp _)))))).
  intros fetch_txns tlb ic fetched t_fetch Hfetch Hsingle Hpaging Hsatp Hstatus Hlegal.
  pose proof (scalar_exact_board_bare_sig_word_load_body
    (set_icache (set_tlb h tlb) ic) sys platform
    (bv_extract 20 12 raw) (bv_extract 15 5 raw)
    Hva Hbare Hallow Hpaging Hsatp Hstatus Hlegal) as Hbody.
  exists tlb.
  intros body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols.
  destruct (Hbody body Hhart Hcache HS Hpmm Hhartid Hclint Hcontrols)
    as (translated & bytes & txns & devices & ti & ta & tr & Hdevices & Hrest).
  exists translated, bytes, txns, devices, ti, ta, tr.
  split; [exists platform; now rewrite <- Hva | exact Hrest].
Qed.

Theorem scalar_exact_board_observed_bare_sig_fp_load_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_bare_sig_fp_load_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  exact (scalar_exact_board_observed_routed_fp_load_source_matcher initial_ram disk sectors
    scalar_exact_board_sig_fp_read i sys h s waiting final final_mem trace Hboundary
    (scalar_exact_board_observed_bare_sig_fp_load_provider _ _ _ _ _ _ Hadmit) Hrun).
Qed.
