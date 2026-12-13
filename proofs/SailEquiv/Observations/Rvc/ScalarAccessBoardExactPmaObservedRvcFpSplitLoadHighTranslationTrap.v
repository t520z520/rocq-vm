(** * Reflect an observed compressed high-fragment FP load translation trap at the exact board boundary *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpLoadVirtualFault JumpAlignment.

Theorem scalar_exact_board_observed_rvc_fp_split_load_high_translation_trap `{FloatOps}
    sys h s step_no half fmt rs rd (imm : bv 12) compressed first walk_low pa_low mid_tlb walk_high exc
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
  let va_high := @add_vec_int 64 va first in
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
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa_low (Z.to_nat first) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high ram ram ->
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
  exists trapped reads_low,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = va_high /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ ((walk_low ++ reads_low) ++ walk_high))) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va va_high Hsource_decode HC Hdecode Hexecute Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Hpaged Hsource_low Hwalk_low Hallow_low Hrange_low Hsource_high Hwalk_high Hepc Hsd Htrap Hrun Hobserved.
  set (shape := fun txns : list BusTxn =>
    exists reads_low, txns = (walk_low ++ reads_low) ++ walk_high).
  assert (Hcanonical : forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists body tlb2 exception data_txns t_read,
      shape data_txns /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc va_high tlb2) /\
      bus_txns_step bus data_txns ram ram /\
      Forall scalar_ram_load_store_success data_txns /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception va_high, sail_pc body)))
        (body, mem) t_read).
  { intros entry postfetch ai Hpostfetch Hentry_cache Hentry_controls.
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hpostfetch Hpaging Hsatp)
      as Hdata_paging.
    pose proof Hentry_controls as Hentry_sv39.
    destruct Hentry_controls as [Hentry_pma Hentry_htif Hentry_ukte Hentry_sse Hentry_pbmt].
    destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg postfetch entry rom ram
      AccLoad va walk_low pa_low mid_tlb Hpostfetch Hentry_cache Hdata_paging Sv39PermLoad
      (fun _ => Hentry_ukte) Hentry_sse Hentry_pbmt
      (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
        (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hentry_pma)
        (R_hart_pmp _ _ Hpostfetch) Hlegal Hentry_htif) Hsource_low Hwalk_low)
      as (mid & t_low & Hrun_low & Hproject_low & Hdata & Hdata_cache & Hdata_frame).
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 entry mid
      Hdata_frame Hentry_sv39) as Hmid_controls.
    destruct (scalar_exact_board_load_translation_fault_context (set_tlb postfetch mid_tlb) mid rom ram va_high
      walk_high exc Hdata Hdata_cache Hmid_controls Hpaging Hsatp Hlegal Hsource_high Hwalk_high)
      as (exception & t_high & Hkind & Hrun_high & Hproject_high).
    destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hdata_paging) as [t_page Hpage].
    rewrite Hpaged in Hpage.
    destruct (scalar_exact_board_two_fragment_load_high_translation_fault
      0x80000000 cs priv tlb1 mid_tlb entry mid rom ram va pa_low w first ai exc exception
      walk_low walk_high t_page t_low t_high Hsize Hbounds Hsplit Hpaged eq_refl
      Hpage Hsource_low Hwalk_low Hrun_low
      (scalar_exact_board_sv39_pma _ _ Hmid_controls)
      (scalar_exact_board_sv39_htif _ _ Hmid_controls)
      (R_hart_pmp _ _ Hdata) Hlegal Hallow_low Hrange_low Hsource_high Hwalk_high Hkind Hrun_high)
      as (reads_low & t_canonical & _ & Hload_empty & Hdata_bus & Hdata_safe & _ & Hcanonical_read).
    exists mid, mid_tlb, exception, ((walk_low ++ reads_low) ++ walk_high), t_canonical.
    cbn zeta.
    split; [now exists reads_low|].
    exact (conj Hkind (conj Hload_empty (conj Hdata_bus (conj Hdata_safe
      (conj Hdata (conj Hdata_cache (conj Hdata_frame Hcanonical_read))))))). }
  destruct (scalar_exact_board_observed_rvc_fp_load_from_virtual_fault
    sys h s step_no half fmt rs rd imm compressed exc va_high shape
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm
    Hcanonical Hepc Hsd Htrap Hrun Hobserved)
    as (trapped & data_txns & Hcause & Htarget & (reads_low & ->) & Hround).
  exists trapped, reads_low.
  exact (conj Hcause (conj Htarget Hround)).
Qed.
