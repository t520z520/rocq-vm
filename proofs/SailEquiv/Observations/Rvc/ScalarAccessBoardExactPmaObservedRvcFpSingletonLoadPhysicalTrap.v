(** * Reflect an observed paged singleton FLW or FLD physical access trap *)
From Stdlib Require Import List ZArith Lia.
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
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess
  ScalarAccessBoardBoundary ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessSourceFpLoadFault ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault.


From RocqVMProofs.SailEquiv Require Import PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessSetupPmm
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault ScalarAccessSampledActiveInversion
  SailRunDeterminism ScalarAccessActiveBaseInversion ScalarAccessFpLoadInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpLoadVirtualFault JumpAlignment
  ScalarAccessBoardExactPmaFpSingletonLoadPhysicalFault.

Theorem scalar_exact_board_observed_rvc_fp_singleton_load_physical_trap `{FloatOps}
    sys h s step_no half fmt rs rd (imm : bv 12) compressed walk pa pmp_fault final_tlb
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let fault_va := match pmp_fault with
    | Some fault => scalar_fault_address va pa fault
    | None => va
    end in
  decode16 half = Some (I_FLoad fmt rd rs (sext64 imm)) ->
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) ->
  Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_load fmt imm rs rd)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa final_tlb) ->
  bus_txns_step bus walk ram ram ->
  (match pmp_fault with
   | Some fault =>
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true /\
       scalar_first_denied
         (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault
   | None => pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None
   end) ->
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
  exists trapped reads,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code ExcLoadAccessFault /\ target = fault_va /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ (walk ++ reads))) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va fault_va
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds
    Hsplit Hpaged Hsource Hwalk Hdenied Hepc Hsd Htrap Hrun Hobserved.
  set (shape := fun txns : list BusTxn =>
    exists reads, txns = walk ++ reads).
  destruct (scalar_exact_board_observed_rvc_fp_load_from_virtual_fault
    sys h s step_no half fmt rs rd imm compressed ExcLoadAccessFault fault_va shape
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm
    ltac:(intros entry postfetch ai Hhart Hcache Hcontrols;
      destruct (scalar_exact_board_fp_singleton_load_physical_fault_from_walks
        postfetch entry rom ram fmt va pa pmp_fault walk final_tlb
        Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hbounds Hsplit Hpaged
        Hsource Hwalk Hdenied)
        as (translated & reads & data_trace & Hload & Hbus & Hsafe & Htranslated & Htranslated_cache & Hframe & Hvirtual);
      exists translated, final_tlb, (ST.E_Load_Access_Fault tt),
        (walk ++ reads), data_trace;
      cbn zeta;
      split; [now exists reads|];
      split; [constructor|];
      exact (conj Hload (conj Hbus (conj Hsafe (conj Htranslated (conj Htranslated_cache (conj Hframe Hvirtual)))))))
    Hepc Hsd Htrap Hrun Hobserved)
    as (trapped & data_txns & Hcause & Htarget & (reads & ->) & Hround).
  exists trapped, reads.
  exact (conj Hcause (conj Htarget Hround)).
Qed.
