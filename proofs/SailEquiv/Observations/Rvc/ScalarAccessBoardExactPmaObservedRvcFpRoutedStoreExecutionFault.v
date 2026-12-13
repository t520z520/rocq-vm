(** * Reflect an observed compressed floating-point store fault with a routed board trace *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaFpAlignedLoadAgreement ScalarAccessBoardExactPmaFpAlignedLoadBody
  ScalarAccessFpLoadExecution ScalarAccessFpLoadDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaLoadErrorOrigin PrivEquiv_MretSretMacro ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile.
From RocqVMProofs.SailEquiv Require Import ClintEquiv_Profile.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import SeqMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess
  ScalarAccessBoardBoundary ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpStoreExecution
  ScalarAccessSourceFpStoreFault IrqEquivActive.

Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessSourceFpLoadFault ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault.


From RocqVMProofs.SailEquiv Require Import PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessSetupPmm
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeFocused
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault ScalarAccessSampledActiveInversion
  SailRunDeterminism ScalarAccessActiveBaseInversion ScalarAccessFpLoadInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvcInversion JumpAlignment ScalarAccessFetchDataFrame
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault.

Theorem scalar_exact_board_observed_rvc_fp_store_from_routed_execution_fault `{FloatOps}
    sys h s step_no half fmt rs src (imm : bv 12) compressed exc fault_va (data_shape : list BusTxn -> Prop)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  decode16 half = Some (I_FStore fmt rs src (sext64 imm)) ->
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) ->
  Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_store fmt imm rs src)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  scalar_pmm_disabled s eff ->
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
        (word_to_le_bytes w (read_freg h src)) data_txns (StoreFault exc fault_va [] tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem) t_read) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc, cause = exception_code exc ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code exc)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause target) ->
  exists trapped data_txns,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = fault_va /\ data_shape data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ data_txns)) trapped sys /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpmm
    Hcanonical Hepc Hsd Htrap Hrun Hobserved.
  assert (Hsame : scalar_source_board_ram sys ram = sys).
  { unfold ram. destruct sys. reflexivity. }
  destruct (scalar_exact_board_observed_rvc_fp_store_from_routed_written_ram_fault
    sys h s step_no half fmt rs src imm compressed exc fault_va ram data_shape
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpmm
    ltac:(intros entry postfetch Hentry Hcache Hcontrols Hpmm' HS _ Hmhartid;
      rewrite Hsame; exact (Hcanonical entry Hentry Hcache Hcontrols Hpmm' HS Hmhartid))
    Hepc Hsd Htrap Hrun Hobserved) as (trapped & data_txns & Hresult).
  rewrite Hsame in Hresult.
  now exists trapped, data_txns.
Qed.
