(** * Source-driven compressed floating-point virtual load fault with a general board bus trace *)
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
From RocqVMProofs.SailEquiv Require Import ClintEquiv_Profile SeqMacro
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeFocused.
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
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap
  ScalarAccessActiveRvcInversion JumpAlignment SailMacroOutcome ScalarAccessFetchDataFrame.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaRvcFpLoadBodyCallback.

Theorem scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source_with_callback `{FloatOps}
    sys h s step_no half fmt rs rd (imm : bv 12) compressed exc fault_va (data_shape : list BusTxn -> Prop)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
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
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      data_shape data_txns /\
      board_mmio_trace board data_txns = devices /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mem) t_read) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exception, scalar_address_exception exc exception ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code exc)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists trapped data_txns devices,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    data_shape data_txns /\
    board_mmio_trace board data_txns = devices /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap false (exception_code exc) fault_va) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped sys /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va Hsource_decode HC Hdecode Hexecute Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hcanonical Hepc Hsd Htrap Hrun.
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
  pose proof (scalar_successful_ram_transactions_routable board fetch_txns ram ram
    Hsafe_fetch Hfetch_bus) as Hfetch_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_txns sys ram
    Hsingle Hfetch_requests Hfetch_bus) as Hfetch_route.
  replace (scalar_source_board_ram sys ram) with sys in Hfetch_route
    by (unfold ram; destruct sys; reflexivity).
  rewrite Hsource_decode in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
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
  assert (Hentry_sampled_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_sampled_data_register_frame s entry Hentry_sampled_frame) as Hentry_register.
  assert (Hentry_clint : R_clint_hart_zero (sys_clint sys) entry).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite (Hentry_register _) by (reflexivity || discriminate); assumption. }
  assert (Hentry_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (Hentry_register _) by (reflexivity || discriminate). exact Hmhartid. }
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
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction false t_irq [] t_fetch
    observed executed t_active HC Hdecode Hexecute Hirq Hreenter Hsail_fetch Hlanding Hactive)
    as (outcome & t_exec & Hexec & Hexit).
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  set (postfetch := set_icache (set_tlb h tlb1) ic1) in Hpostfetch.
  destruct (Hcanonical entry Hpostfetch Hentry_cache Hentry_controls Hentry_clint Hentry_mhartid)
    as (mid & tlb2 & exception & data_txns & devices & t_canonical & Hshape & Hprojection & Hkind & Hload_empty &
      Hdata_bus & Hdata & Hdata_cache & Hdata_frame & Hcanonical_read).
  set (h_data := set_tlb postfetch tlb2) in *.
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (entry, mem) outcome executed t_exec Hexec)
    as (accessed & [payload|outer] & t_read & Hread & Hend).
  - destruct (sail_vmem_read_success_inversion handle Hno_extra _ _ _ _ _ _ _ Hread)
      as (info & address & configured & addressed & ti & ta & tr & Hinfo & Haddr & Hdata_run & _).
    destruct (sail_exact_board_load_setup_inversion 0x80000000 postfetch entry mem w rs imm
      info (ST.Ext_DataAddr_OK address) configured addressed ti ta
      Hpostfetch Hpaging Hsatp Hstatus Hentry_pmm Hinfo Haddr)
      as (Hai & _ & Haddress & Haddressed & _).
    injection Haddress as Haddress. subst info address addressed.
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hdata_run Hcanonical_read)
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
    set (ctx := scalar_address_exception_context exception fault_va).
    destruct (scalar_split_load_reported_trap
      (ST.register_lookup sail_priv_reg mid) ctx (sail_pc mid) va)
      as (reported & Hreported & Hreported_label).
    rewrite Hinner in Hoffset.
    change (outer = Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid))
        (ST.Virtaddr va)) in Hoffset.
    pose proof (eq_trans Hoffset Hreported) as Houter.
    rewrite Houter in Hexit. subst observed.
    assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome reported)).
    { eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
    rewrite Hreported_label in Hfault. unfold ctx in Hfault.
    rewrite (scalar_address_exception_outcome exc exception fault_va Hkind) in Hfault.
    specialize (Htrap exception Hkind). destruct Htrap as [Hmachine Hvec].
    set (trapped := apply_trap h_data false (exception_code exc) fault_va).
    assert (Htrap_buf : hart_sbuf trapped = []).
    { unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
      destruct (_ && _)%bool; exact Hempty. }
    assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped sys).
    { assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
        tlb1 va w data_txns (LoadFault exc fault_va tlb2)) by now rewrite Hempty.
      assert (Hevent_bus : bus_txns_step bus (fetch_txns ++ data_txns) sys sys)
        by (eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]).
      assert (Hdrain : bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) sys sys)
        by (rewrite Htrap_buf; constructor).
      assert (Hbuf_frame : set_sbuf trapped [] = trapped).
      { clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
      assert (Htraced : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
        (mkHartMacroObservation (HTrap false (exception_code exc) fault_va)
          ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped))) (set_sbuf trapped []) sys).
      { eapply LabeledMacro with
          (event := HBus (fetch_txns ++ data_txns)) (h1 := trapped) (b1 := sys).
        - exact Hempty.
        - apply LabeledBoundaryBus.
          eapply StepUsing_FP_LoadFault with (fw := fmt) (frd := rd) (rs1 := rs)
            (imm := sext64 imm) (tlb1 := tlb1) (tlb2 := tlb2) (ic1 := ic1)
            (len := 2) (raw := zext32 half) (txns1 := fetch_txns) (txns2 := data_txns).
          + exact Hwait.
          + exact Hnone.
          + exact Hsource_fetch.
          + exact Hfp.
          + exact Hsource_load.
        - exact Hevent_bus.
        - exact Hdrain. }
      now rewrite Hbuf_frame, Htrap_buf, app_nil_r in Htraced. }
    assert (Hdata_entry_frame : scalar_fetch_data_reg_frame sampled mid).
    { eapply scalar_fetch_data_reg_frame_trans.
      - eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
        + intros r Htlb _. exact (Hfetch_frame r Htlb).
        + apply scalar_fetch_data_reg_frame_nextpc.
      - intros r Htlb _. exact (Hdata_frame r Htlb). }
    pose proof (scalar_board_controls_from_sampled_data_frame s mid Hdata_entry_frame)
      as Hmid_control_frame.
    pose proof (scalar_board_sampled_data_register_frame s mid Hdata_entry_frame) as Hframe.
    assert (Hbody_devices : R_sail_board_devices sys mid).
    { pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary_initial) as [[Hmsip Hcmp Htime] Hsignals].
      constructor.
      - constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption.
      - unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
    assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) mid).
    { apply (scalar_software_mip_frame_congr cs _ s_irq mid); [reflexivity|reflexivity| |].
      - unfold sail_mip_raw, SailIrqUpdate.r_mip.
        rewrite Hdata_entry_frame by discriminate.
        unfold sampled.
        now rewrite sample_retirement_lookup_other by reflexivity.
      - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
    assert (Hbody_res : R_sail_reservation (hart_reservation h_data) mid).
    { pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary_initial) as Hreserve.
      unfold R_sail_reservation in Hreserve |- *.
      rewrite (Hframe sail_reservation_addr_reg) by (reflexivity || discriminate).
      exact Hreserve. }
    assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0).
    { rewrite (Hframe (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
      exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary_initial). }
    assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa mid))
      (MachineWord.N_to_word 1 1) = true).
    { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
    assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys
      (scalar_source_board_tick (scalar_source_board trapped sys ram))).
    {
      assert (Hstep : board_hart_step board 0%nat sys h
        (HBus (fetch_txns ++ data_txns)) trapped).
      { assert (Hpost_data : h_data = set_icache (set_tlb h tlb2) ic1).
        { unfold h_data, postfetch. destruct h; reflexivity. }
        unfold trapped. rewrite Hpost_data.
        change (hart_step_direct cfg irqs mtime h
          (HBus (fetch_txns ++ data_txns))
          (apply_trap (set_icache (set_tlb h tlb2) ic1)
            false (exception_code exc) fault_va)).
        eapply (@StepUsing_FP_LoadFault _ translate_addr_direct HartEvent
          (fun _ ev => ev)).
        - exact Hwait.
        - exact Hnone.
        - exact Hsource_fetch.
        - exact Hfp.
        - now rewrite Hempty. }
      assert (Hroute : bus_txns_step (bus_route_step board (MasterHart 0))
        (fetch_txns ++ data_txns) sys sys).
      { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
      eapply rt_trans with (y := scalar_source_board trapped sys (sys_ram sys)).
      - apply rt_step.
        eapply Sys_HartBus with (hid := 0%nat) (sys1 := sys); [|exact Hstep|exact Hroute].
        exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary_initial).
      - apply rt_step. apply Sys_ClintTick. }
    destruct (scalar_exact_board_ordinary_trap_finalize_excinst_offset_controls
      0x80000000 sys h h_data s s_irq mid step_no exc exception fault_va (ST.Virtaddr va)
      reported _ t_update t_active Hboundary_initial Hbody_mhartid Hkind Hdata Hwait Hbody_devices Hbody_mip
      Hdata_cache Hmid_control_frame Hbody_res HS_body Hepc Hsd Hmachine Hvec Hupdate Hirq_active
      (eq_sym Hreported) Hactive Hschedule)
      as (expected & expected_trace & Hmacro_final & Hobs_final & Hround & Hboundary_final & Hcontrols_final).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hmacro_final)
      as (Hwaiting' & Hfinal' & Hmem' & Htrace').
    subst final trace.
    exists trapped, data_txns, devices. cbn zeta.
    split; [exact Hshape|]. split; [exact Hprojection|]. split; [exact Hfault|].
    split; [exact Hsource|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
    split; [exact Hround|]. split; [exact Hboundary_final|].
    split; [exact Hcontrols_final|].
    unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
    destruct (_ && _)%bool; reflexivity.
Qed.

(** Backwards-compatible load-access-fault specialization.  The generic
    theorem above accepts a source/Sail body callback for any source exception;
    this wrapper builds that callback from the earlier translated-load body
    premise. *)
Theorem scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source `{FloatOps}
    sys h s step_no half fmt rs rd (imm : bv 12) compressed fault_va final_tlb
    (data_shape : list BusTxn -> Prop) tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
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
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_translated_load_access_fault_body sys
    (set_icache (set_tlb h tlb1) ic1) va fault_va w final_tlb
    (fun data _ => data_shape data) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2
    (if (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code ExcLoadAccessFault)))%bool
     then csr_stvec cs else csr_mtvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2
    (if (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code ExcLoadAccessFault)))%bool
     then csr_stvec cs else csr_mtvec cs) = Z_to_bv 2 1) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists trapped data_txns devices,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram) in
    data_shape data_txns /\
    board_mmio_trace board data_txns = devices /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap false (exception_code ExcLoadAccessFault) fault_va) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) fault_va)
        (fetch_txns ++ data_txns)) trapped sys /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w va
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatch
    Hpaging Hsatp Hstatus Hpmp Hpmm Hbody Hepc Hsd Hmachine Hvec Hrun.
  assert (Hcanonical : forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      data_shape data_txns /\ board_mmio_trace board data_txns = devices /\
      scalar_address_exception ExcLoadAccessFault exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault ExcLoadAccessFault fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mem) t_read).
  { eapply scalar_exact_board_translated_fp_load_body_callback; exact Hbody. }
  eapply scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source_with_callback
    with (exc := ExcLoadAccessFault) (fault_va := fault_va)
      (data_shape := data_shape) (tlb1 := tlb1) (ic1 := ic1)
      (fetch_txns := fetch_txns) (fetched := fetched) (t_fetch := t_fetch).
  - exact Hsource_decode.
  - exact HC.
  - exact Hdecode.
  - exact Hexecute.
  - exact Hfp.
  - exact Hboundary.
  - exact Hwait.
  - exact Hnone.
  - exact Hmatch.
  - exact Hpaging.
  - exact Hsatp.
  - exact Hstatus.
  - exact Hpmp.
  - exact Hpmm.
  - exact Hcanonical.
  - exact Hepc.
  - exact Hsd.
  - intros exception Hkind.
    inversion Hkind; subst exception. split.
    + intros _. exact Hmachine.
    + exact Hvec.
  - exact Hrun.
Qed.
