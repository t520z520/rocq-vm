(** * Source replay for compressed bare aligned FP load PMA/PMP faults *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardExactPmaBoundary BoundaryOutcomeAgreement
  SeqMacroOutcome ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBareAlignedLoadAddressTrap
  ScalarAccessBoardExactPmaRvcFpRoutedVirtualFaultSource ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody ScalarAccessPaging ScalarAccessAlignedSource
  ScalarAccessAlignedLoadPmpRun
  MemComposition
  ScalarAccessFpLoadExecution MacroSchedule ScalarPagingProfilePreservation ScalarAccessSetupPmm
  PmpEquiv HartStateEquiv ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary ScalarAccessBoardMachinePmmFramedChain ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMixedRawDataTrapReplay.
From RocqVMProofs.SailEquiv Require Import SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    let w := scalar_fp_access_width Fp64 in
    translation_active cs eff = false /\
    is_aligned va w = true /\
    (pmp_check (csr_pmp cs) eff va w AccLoad = false \/
     pma_check_access cfg va w AccLoad false false = None).

Definition scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & rd & imm
    & Hfetch & Hbus & Hdecode16 & Hbare & Haccess_aligned & Hdenied).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (target := va).
  set (w := scalar_fp_access_width Fp64).
  set (final_tlb := tlb).
  assert (Hbody : scalar_exact_board_translated_load_access_fault_body sys postfetch va target w final_tlb
      (fun data devices => data = [] /\ devices = [])).
  { intros entry Hhart Hcache Hhartid Hclint Hcontrols.
    pose proof (scalar_paging_registers_from_hart postfetch entry
      (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hhart Hpaging Hsatp) as Hregisters.
    destruct (scalar_exact_board_bare_aligned_load_address_protection_denied 0x80000000
      (hart_csr h) (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va w
      ltac:(lia) Hregisters Hbare Haccess_aligned (R_hart_pmp _ _ Hhart) Hpmp
      (scalar_exact_board_sv39_pma _ _ Hcontrols) Hdenied)
      as (t_read & Hvirtual).
    assert (Hload : load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
      [] tlb va w [] (LoadFault ExcLoadAccessFault va tlb)).
    { unfold load_scalar_using, va, w. rewrite Haccess_aligned, andb_false_r, split_access_chunks_aligned.
      - apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault with (pa := va).
        + apply TransDirect_Bare. exact Hbare.
        + exact Hdenied.
      - now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
    assert (Hhart_after : R_hart (set_tlb postfetch final_tlb) entry).
    { unfold postfetch, final_tlb.
      replace (set_tlb (set_icache (set_tlb h tlb) ic) tlb)
        with (set_icache (set_tlb h tlb) ic) by (destruct h; reflexivity).
      exact Hhart. }
    exists entry, [], [], t_read.
    split; [split; reflexivity|].
    split; [exact Hvirtual|].
    split; [exact Hload|].
    split; [constructor|].
    split; [reflexivity|].
    split; [exact Hhart_after|].
    split; [exact Hcache|].
    intros r Hneq. reflexivity.
  }
  destruct (@scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed target final_tlb
    (fun data => data = []) tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    ltac:(intros entry Hhart Hcache Hhartid Hclint Hcontrols;
      destruct (Hbody entry Hhart Hcache Hhartid Hclint Hcontrols)
        as (translated & data & devices & tread & Hshape & Hrun_data & Hload & Hbus_data & Hmmio
          & Htranslated & Htlb & Hframe);
      exists translated, data, devices, tread;
      split; [exact (proj1 Hshape)|]; split; [exact Hrun_data|]; split; [exact Hload|];
      split; [exact Hbus_data|]; split; [exact Hmmio|]; split; [exact Htranslated|];
      split; [exact Htlb|]; exact Hframe)
    Hepc Hsd Hgva (Hvec (exception_code ExcLoadAccessFault)) Hfixed)
    as (trapped & data_txns & devices & Hshape & Hmmio & Hobserved & Hlabel & _ & Hmem
      & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) target)
    (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs. split; [exact Hmem|]. split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _]. eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic. exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hfetch Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split; [right; now exists sys|]. destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_bare_aligned_physical_load_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
