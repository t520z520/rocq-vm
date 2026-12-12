(** * Reflect an observed floating-point virtual load fault with a general board bus trace *)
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

Theorem scalar_exact_board_observed_fp_load_from_routed_virtual_fault `{FloatOps}
    sys h s step_no raw fmt exc fault_va (data_shape : list BusTxn -> Prop)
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
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      Forall scalar_ram_load_store_success data_txns /\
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w rs rd imm va Hopcode Hwidth Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hcanonical Hepc Hsd Htrap Hrun Hobserved.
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
  assert (Hentry_clint : R_clint_hart_zero (sys_clint sys) entry).
  { pose proof (scalar_fetch_data_preserves_board_devices sys s fetched entry Hfetch_frame
      ltac:(intros; reflexivity) Hdev) as [Hclint _].
    exact Hclint. }
  assert (Hentry_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched entry (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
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
  destruct (Hcanonical entry Hpostfetch Hentry_cache Hentry_controls Hentry_clint Hentry_mhartid)
    as (mid & tlb2 & exception & data_txns & t_canonical & Hshape & Hkind & Hload_empty &
      Hdata_bus & Hdata_safe & Hdata & Hdata_cache & Hdata_frame & Hcanonical_read).
  set (h_data := set_tlb postfetch tlb2) in *.
  destruct (scalar_sail_fp_load_run_inversion handle fmt imm rs rd
    (entry, mem) outcome body t_exec Hexec)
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
    rewrite Houter in Hexit. destruct Hexit as [-> ->].
    assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome reported)).
    { eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
    rewrite Hreported_label in Hfault. unfold ctx in Hfault.
    rewrite (scalar_address_exception_outcome exc exception fault_va Hkind) in Hfault.
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault)
      as Hsame.
    injection Hsame as Hcause Htarget.
    destruct (Htrap exc Hcause) as [Hmachine Hvec].
    subst cause target.
    set (trapped := apply_trap h_data false (exception_code exc) fault_va).
    assert (Htrap_buf : hart_sbuf trapped = []).
    { unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
      destruct (_ && _)%bool; exact Hempty. }
    assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped sys).
    { pose proof (scalar_source_fp_load_fault_from_served_data cfg irqs mtime bus h sys sys sys sys
        fmt rs rd (sext64 imm) raw tlb1 ic1 tlb2 fetch_txns data_txns exc fault_va Hwait Hnone Hempty Hfp
        Hsource_fetch Hload_empty Hfetch_route Hdata_bus) as Hsource.
      change (bus_txns_step bus (scalar_drain_txns (hart_sbuf trapped)) sys sys ->
        hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
          (mkHartMacroObservation (HTrap false (exception_code exc) fault_va)
            ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf trapped)))
          (set_sbuf trapped []) sys) in Hsource.
      rewrite Htrap_buf, app_nil_r in Hsource.
      assert (Hdrain : bus_txns_step bus (scalar_drain_txns []) sys sys) by constructor.
      specialize (Hsource Hdrain).
      replace (set_sbuf trapped []) with trapped in Hsource; [exact Hsource|].
      clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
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
    exists trapped, data_txns. cbn zeta.
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hshape|]. split; [exact Hsource|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
    split; [exact Hround|]. split; [exact Hboundary_final|].
    split; [exact Hcontrols_final|].
    unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
    destruct (_ && _)%bool; reflexivity.
Qed.
