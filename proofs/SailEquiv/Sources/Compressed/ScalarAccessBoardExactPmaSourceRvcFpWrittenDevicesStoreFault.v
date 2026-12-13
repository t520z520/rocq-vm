(** * Source-labelled compressed floating-point store faults after a partial device write *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv PCBridge
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenDevicesFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedMisalignedSingletonStoreBody.

From RocqVMProofs.SailEquiv Require Import SigEquiv.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_source_rvc_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace
    (half : word16) txns tlb ic rs src (imm : bv 12) exc fault_va written :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let value := read_freg h src in
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  fp_enabled cs = true ->
  fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
  bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  written = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint written) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig written) ->
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    R_sail_sig (sys_sig sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb_end exception data_trace tr,
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault exc fault_va [] tlb_end) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        written /\
      R_hart (set_tlb postfetch tlb_end) body /\
      R_scalar_direct_translation_cache tlb_end body /\
      R_clint_hart_zero (sys_clint written) body /\
      R_sail_sig (sys_sig written) body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) tr) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros cs priv eff va value Hmachine Hexit Htick Hwait Hnone Hfs Hsource Hbus Hdecode16
    Hwritten Hcallback Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hsource Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  set (ram_after := sys_ram sys).
  destruct (@scalar_exact_board_observed_rvc_fp_store_from_routed_written_devices_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm compressed exc fault_va
    (sys_clint written) (sys_sig written) (fun _ => True)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid)
        as (body & tlb_end & exception & data_trace & tr & Hproof);
      exists body, tlb_end, exception, data_trace, tr;
      refine (conj I _);
      destruct Hproof as (Hkind & Hstore & Hroute & Hrelated & Hcache' & Hclint' & Hsig' & Hframe & Hexec);
      refine (conj Hkind (conj Hstore (conj _ (conj Hrelated (conj Hcache' (conj Hclint' (conj Hsig' (conj Hframe Hexec))))))));
      now rewrite <- Hwritten)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data & Hobserved & _ & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  rewrite <- Hwritten in Hlabel.
  try rewrite <- Hwritten in Hexact.
  try rewrite <- Hwritten in Hclocked.
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped written ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) fault_va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [unfold sys_final; rewrite Hwritten; exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hmatched_source & Hmatched_bus & _).
        change (icache_byte_matches_ram ram_after (hart_icache trapped)).
        rewrite Hic.
        assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (clear; lia).
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) Hsize
          Hcoherent Hmatched_source Hmatched_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists written. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

