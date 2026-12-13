(** * Classify an observed FP store whose first translation fragment faults *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  MachineRegisterEquiv
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardTranslationProfile ScalarAccessBoardExactPmaFpAlignedLoadAgreement
  ScalarAccessBoardExactPmaFpAlignedLoadBody ScalarAccessFpLoadExecution ScalarAccessFpLoadDecode
  ScalarAccessRawFpMemoryEncoding ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates
  ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaLoadErrorOrigin PrivEquiv_MretSretMacro
  ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish
  ScalarAccessBoardSoftwareMip ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess ScalarAccessBoardBoundary
  ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge
  ScalarAccessBoardScalarSetup ScalarAccessBoardExactPmaObservedRamTrapFinish ScalarAccessSourceFpLoadFault
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault PmpEquiv Sv39EquivWalkBody
  ScalarAccessPaging ScalarAccessSetupPmm ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault
  ScalarAccessSampledActiveInversion SailRunDeterminism ScalarAccessActiveBaseInversion
  ScalarAccessFpLoadInversion ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTwoFragmentRamLoadFault
  ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap
  ScalarAccessBoardExactPmaFpSplitStoreHighTranslationFault
  ScalarAccessBoardExactPmaObservedWrittenRamTrapFinish ScalarAccessSourceFpStoreFault IrqEquivActive
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessVirtualEntry ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap
  ScalarAccessBoardExactPmaObservedFpSplitStoreHighTranslationTrap
  ScalarAccessBoardExactPmaObservedFpStoreFirstTranslationTrap
  ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVM.ISA Require Import Decode.

From RocqVMProofs.SailEquiv Require Import ScalarAccessFetchDataFrame
  ScalarAccessActiveRvcInversion JumpAlignment.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_rvc_fp_store_first_translation_trap `{FloatOps}
    sys h s step_no half fmt rs src (imm : bv 12) compressed tlb1 ic1 fetch_txns fetched t_fetch walk exc
    waiting final final_mem trace cause target :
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
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let s_irq := sail_mip_before_callback s in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let postfetch := set_icache (set_tlb h tlb1) ic1 in
  decode16 half = Some (I_FStore fmt rs src (sext64 imm)) ->
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) ->
  Sail.execute compressed = ST.returnM (ST.ExecuteAs (scalar_sail_fp_store fmt imm rs src)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state s_irq)
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  ((is_aligned va w = true /\
      scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) \/
    exists first, 0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first)) ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall fault, cause = exception_code fault ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code fault)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause target) ->
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = va /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ walk)) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\ hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va s_irq entry postfetch
    Hsource_decode Hc Hdecode Hlower Hfp Hboundary Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hgeometry
    Hsource Hwalk Hepc Hsd Htrap Hrun Hobserved.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary_initial). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  pose proof Hmatched as Hmatched_initial.
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  destruct (scalar_exact_board_postfetch_ram_trap_frame_at 2 sys h s fetched tlb1 ic1
    Hboundary_initial Hfetch_frame
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask))
    as (_ & _ & _ & Hentry_frame & _ & _).
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (t_irq & Hirq).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & Hlanding & Hpostfetch & _ & _).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary_initial) as Hmisa_reg.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active : ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & executed & t_active & Hactive).
  set (instruction := scalar_sail_fp_store fmt imm rs src).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction false t_irq [] t_fetch
    observed executed t_active Hc Hdecode Hlower Hirq Hreenter Hsail_fetch Hlanding Hactive)
    as (outcome & t_exec & Hexec & Hexit).
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true).
    unfold entry, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetched_misa. exact HS. }
  destruct (scalar_exact_board_fp_store_first_translation_fault postfetch entry rom ram rs src fmt imm exc walk
    Hpostfetch Hentry_cache Hpaging Hsatp Hstatus HS_entry Hlegal Hentry_controls Hentry_pmm
    Hsource Hwalk Hgeometry) as (exception & fault_context & info_trace & address_trace & paging_trace
      & write_trace & Hinfo & Haddress & Hpaging_run & Hkind & Hctx & Hstore & Hdirect_write & Hexplicit).
  destruct (scalar_sail_fp_store_run_inversion handle
    ltac:(intros T e [regs memory]; reflexivity) fmt imm rs src
    (entry, mem) outcome executed t_exec Hexec)
    as (value & read_state & result & t_read & t_write & Hfread & Hwrite & Hexec_result & Htrace).
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_expected & Hexpected).
  pose proof (R_hart_freg _ _ src Hpostfetch) as Hfreg.
  change (read_freg postfetch src = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfread Hexpected_board) as (-> & -> & _).
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (scalar_store_payload w (read_freg postfetch src)) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg entry, fault_context, sail_pc entry))
      (ST.Virtaddr va)))
    (entry, mem) (info_trace ++ address_trace ++ write_trace)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    exact Hexplicit. }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hwrite Hvirtual) as (-> & -> & _).
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg entry) fault_context (sail_pc entry) va)
    as (reported & Hreported & Hreported_label).
  change (outcome = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg entry, fault_context, sail_pc entry)) (ST.Virtaddr va))
    in Hexec_result.
  pose proof (eq_trans Hexec_result Hreported) as Htrap_result.
  rewrite Htrap_result in Hexit. subst observed.
  assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (sail_exception_outcome reported)).
  { eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
  rewrite Hreported_label in Hfault.
  rewrite Hctx in Hfault.
  assert (Hva : (read_xreg postfetch rs + sext64 imm)%bv = va).
  { unfold postfetch, va. reflexivity. }
  rewrite Hva in Hfault.
  rewrite (scalar_address_exception_outcome exc exception va Hkind) in Hfault.
  pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault) as Hsame.
  injection Hsame as Hcause Htarget. subst cause target.
  destruct (Htrap exc eq_refl) as [Hmachine Hvec].
  set (trapped := apply_trap postfetch false (exception_code exc) va).
  pose proof Hstore as Hstore_entry.
  assert (Hfreg_hart : read_freg postfetch src = read_freg h src) by reflexivity.
  rewrite Hfreg_hart in Hstore_entry.
  pose proof Hreported as Hreported_canonical.
  rewrite Hctx in Hreported_canonical.
  destruct (scalar_exact_board_observed_fp_aligned_store_translation_trap_from_active_at
    sys h s step_no (zext32 half) 2 (decode16 half) (ST.F_RVC half) fmt rs src imm tlb1 ic1 fetch_txns fetched t_fetch walk exc exception reported
    _ t_active waiting final final_mem trace Hsource_decode Hfp Hboundary_initial Hwait Hnone
    Hmatched_initial Hstore_entry Hsource Hwalk Hkind (eq_sym Hreported_canonical) Hactive Hepc Hsd Hmachine Hvec Hrun)
    as (Hsource_macro & Hwaiting' & Hmem' & _ & Hround & Hboundary_final & Hcontrols_final).
  exists trapped. cbn zeta. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hsource_macro|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
  split; [exact Hround|]. split; [exact Hboundary_final|]. split; [exact Hcontrols_final|].
  unfold trapped, apply_trap, take_trap, postfetch. cbn beta zeta. destruct (_ && _)%bool; reflexivity.
Qed.

