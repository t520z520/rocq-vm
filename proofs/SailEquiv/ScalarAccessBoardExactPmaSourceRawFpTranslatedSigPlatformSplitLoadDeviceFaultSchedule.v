(** * Source replay of FLD with a successful SIG platform read before a rejected word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From Stdlib Require Import Relations.Relation_Operators.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism MacroSchedule SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  BoardMmioTrace ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary
  ScalarAccessPointerMask ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardControls
  ScalarAccessFpLoadExecution ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaTranslatedFpLoadAccessFaultRound ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadBody
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaKnownSourceFetchMatch.

Definition scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x07 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
    let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw)) in
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccLoad in
    translation_active cs eff = true /\
    exists tlb_data walk,
      translate_addr_direct cfg cs tlb (hart_priv h) AccLoad va walk
        (TransOk scalar_sig_platform_load_pa tlb_data) /\
      pmp_check (csr_pmp cs) eff scalar_sig_platform_load_pa W4 AccLoad = true /\
      pmp_check (csr_pmp cs) eff scalar_sig_platform_split_high_pa W4 AccLoad = true /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
        walk (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors scalar_exact_board_source_raw_fp_translated_sig_platform_split_load_device_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (Hadmit sys h (proj2 (proj2 (proj1 Hboundary))) eq_refl)
    as (Hwait & Hnone & Hfp & raw & fetch_txns & tlb & ic & Hsource_fetch & Hfetch_bus
      & Hopcode & Hwidth & Hactive_page & tlb_data & walk & Hsrc & Hallow & Hafter & Hwalk).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hexact Hpaging Hsatp Hlegal Hcoherent Haligned Hsource_fetch Hfetch_bus)
    as (_ & fetched & t_fetch & Hfetch_ok & Hmatching).
  set (rs := bv_extract 15 5 raw).
  set (imm := bv_extract 20 12 raw).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (fault_va := bv_add_Z va 4).
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (h_read := set_icache (set_tlb h tlb) ic).
  pose proof (scalar_exact_board_translated_sig_platform_split_load_device_fault_body
    h_read sys va walk tlb_data Hactive_page Hsrc Hallow Hafter Hsingle Hwalk
    Hpaging Hsatp Hlegal) as Hbody.
  destruct (@scalar_exact_board_translated_fp_load_access_fault_from_fetch SailFloatOps
    sys h s (input_step_no i) raw Fp64 tlb ic tlb_data fetch_txns fetched t_fetch fault_va _
    Hopcode Hwidth Hfp Hexact Hwait Hnone Hfetch_ok Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hbody Hepc Hsd (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & data_trace & devices & (Hdata & Hdevices) &
      Hprojection & Hsource & Hcanonical & Hobserved & Hclock & Hnext & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected expected_trace.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h (sys_ram sys)
    fetch_txns 4 raw (decode32 raw) tlb ic
    (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hnext_boundary : @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' htrap final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      assert (Htrap_cache : forall hs irq trap_code tval,
          hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
      { intros hs irq trap_code tval. unfold apply_trap.
        destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
          irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
      unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  exists sys', htrap, (mkHartMacroObservation (HTrap false code fault_va) (fetch_txns ++ data_trace)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split.
  - split; [right; exists sys; exact Hsource|].
    destruct Hclock as [[Hsilent _ _] _]. exact Hsilent.
  - now rewrite Hexit, Hwaiting.
Qed.
