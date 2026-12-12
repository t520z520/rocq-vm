(** * Reflect an observed singleton FLW or FLD translation trap at the exact board boundary *)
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
  ScalarAccessVirtualTranslationFault ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap.

Theorem scalar_exact_board_observed_fp_singleton_load_translation_trap `{FloatOps}
    sys h s step_no raw fmt walk exc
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
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let imm := bv_extract 20 12 raw in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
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
  exists trapped,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    cause = exception_code exc /\ target = va /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ walk)) trapped ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w rs rd imm va Hopcode Hwidth Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hsingle_range Hsource_low Hwalk Hepc Hsd Htrap Hrun Hobserved.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  pose proof Hmatched as Hfetch_match.
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch
    & Hfetched & Hfetched_cache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  rewrite (scalar_decode_raw_fp_load raw fmt Hopcode Hwidth) in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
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
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (_ & Hlanding & Hpostfetch & _ & _).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  pose proof (R_hart_frame_tlb _ _ _ (R_hart_sample_retirement h s_irq Hirq_rel) Hfetch_frame)
    as Hfetched_hart.
  destruct (scalar_sail_decode_fp_load_on_board board mem h fetched raw fmt Hfetched_hart
    Hfp HF (fun _ => HD) Hopcode Hwidth) as (t_decode & Hdecode).
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & executed & t_active & Hactive).
  set (instruction := scalar_sail_fp_load fmt imm rs rd).
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no sampled mem
    fetched mem fetched mem raw instruction false t_irq [] t_fetch t_decode observed executed t_active
    Hirq Hreenter Hsail_fetch Hdecode Hlanding Hactive)
    as (body & outcome & t_exec & Hexec & Hexit).
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  set (postfetch := set_icache (set_tlb h tlb1) ic1) in Hpostfetch.
  pose proof (scalar_paging_registers_from_hart postfetch entry eff Hpostfetch Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hregisters) as [t_page Hpage].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (scalar_exact_board_load_translation_fault_context postfetch entry rom ram va walk exc
    Hpostfetch Hentry_cache Hentry_controls Hpaging Hsatp Hlegal Hsource_low Hwalk)
    as (exception & t_walk & Hkind & Htranslate & _).
  destruct (scalar_virtual_load_translation_fault_agrees board cfg translate_addr_direct
    cs priv [] tlb1 entry mem entry mem va w ai walk exc
    (scalar_address_exception_context exception va) t_page t_walk
    (or_intror eq_refl) Hsingle_range Hsource_low
    (scalar_address_exception_outcome exc exception va Hkind) Hpage Htranslate)
    as (t_canonical & Hload & _ & Hcanonical_read).
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (entry, mem) outcome body t_exec Hexec)
    as (accessed & [payload|outer] & t_read & Hread & Hend).
  - destruct (sail_vmem_read_success_inversion handle Hno_extra _ _ _ _ _ _ _ Hread)
      as (info & address & configured & addressed & ti & ta & tr & Hinfo & Haddr & Hdata & _).
    destruct (sail_exact_board_load_setup_inversion 0x80000000 postfetch entry mem w rs imm
      info (ST.Ext_DataAddr_OK address) configured addressed ti ta
      Hpostfetch Hpaging Hsatp Hstatus Hentry_pmm Hinfo Haddr)
      as (Hai & _ & Haddress & Haddressed & _).
    injection Haddress as Haddress. subst info address addressed.
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hdata Hcanonical_read)
      as (Himpossible & _ & _).
    discriminate Himpossible.
  - destruct Hend as (-> & -> & ->).
    destruct (scalar_exact_board_load_error_address_phase
      0x80000000 postfetch entry mem w rs imm outer accessed t_read
      Hpostfetch Hpaging Hsatp Hstatus Hentry_pmm Hread)
      as (inner & t_vmem & t_info & t_addr & Hfragment & Hoffset & _).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfragment Hcanonical_read)
      as (Hinner & -> & _).
    injection Hinner as Hinner.
    set (ctx := scalar_address_exception_context exception va).
    destruct (scalar_split_load_reported_trap
      (ST.register_lookup sail_priv_reg entry) ctx (sail_pc entry) va)
      as (reported & Hreported & Hreported_label).
    rewrite Hinner in Hoffset.
    change (outer = Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg entry, ctx, sail_pc entry))
        (ST.Virtaddr va)) in Hoffset.
    pose proof (eq_trans Hoffset Hreported) as Houter.
    rewrite Houter in Hexit. destruct Hexit as [-> ->].
    assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome reported)).
    { eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
    rewrite Hreported_label in Hfault. unfold ctx in Hfault.
    rewrite (scalar_address_exception_outcome exc exception va Hkind) in Hfault.
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault)
      as Hsame.
    injection Hsame as Hcause Htarget.
    destruct (Htrap exc Hcause) as [Hmachine Hvec].
    subst cause target.
    set (trapped := apply_trap postfetch false (exception_code exc) va).
    destruct (scalar_exact_board_observed_fp_aligned_load_translation_trap_from_active
      sys h s step_no raw fmt tlb1 ic1 fetch_txns fetched t_fetch walk exc exception reported
      _ t_active waiting final final_mem trace Hopcode Hwidth Hfp Hboundary_initial Hwait Hnone
      Hfetch_match Hload Hsource_low Hwalk Hkind (eq_sym Hreported) Hactive
      Hepc Hsd Hmachine Hvec Hrun) as (Hsource & Hwaiting' & Hmem' & _ & Hround & Hboundary_final & Hcontrols_final).
    exists trapped. cbn zeta.
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hsource|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
    split; [exact Hround|]. split; [exact Hboundary_final|].
    split; [exact Hcontrols_final|].
    unfold trapped, apply_trap, take_trap, postfetch. cbn beta zeta.
    destruct (_ && _)%bool; reflexivity.
Qed.
