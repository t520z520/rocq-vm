(** * Reflect an observed compressed floating-point store fault with a routed trace that can commit CLINT writes *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintStoreTrapFinalize.
Import ListNotations.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRamTrapFinish
  ScalarAccessSourceFpLoadFault ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault.


From RocqVMProofs.SailEquiv Require Import PmpEquiv Sv39EquivWalkBody ScalarAccessPaging ScalarAccessSetupPmm
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect ScalarAccessBoardExactPmaFpAlignedLoadFaultFragment
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault ScalarAccessSampledActiveInversion
  SailRunDeterminism ScalarAccessActiveBaseInversion ScalarAccessFpLoadInversion
  ScalarAccessBoardExactPmaLoadSetupInversion ScalarAccessExecuteLoadInversion
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaLoadBoardFinishLength ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaTranslation ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaObservedFpAlignedLoadTranslationTrap.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvcInversion JumpAlignment ScalarAccessFetchDataFrame
  ScalarAccessBoardExactPmaObservedFpAlignedStoreTranslationTrap.

Theorem scalar_exact_board_observed_rvc_fp_store_from_routed_written_clint_fault_classified `{FloatOps}
    sys h s step_no half fmt rs src (imm : bv 12) compressed exc fault_va (clint_written : ClintState) (data_shape : list BusTxn -> Prop)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_after := mem in
  let sys_after := BuildSysState (sys_harts sys) rom ram clint_written
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) in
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
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
        (word_to_le_bytes w (read_freg h src)) data_txns (StoreFault exc fault_va [] tlb2) /\
      bus_txns_step bus data_txns sys sys_after /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      R_clint_hart_zero clint_written body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) t_read) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap false (exception_code exc) fault_va) ->
    let delegated := (negb (bool_decide (priv = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N (exception_code exc)))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists trapped data_txns,
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys_after ram) in
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (HTrap false (exception_code exc) fault_va) /\
    data_shape data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped sys_after /\
    waiting = false /\ final_mem = mem_after /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem mem_after sys_after bus cs priv eff w va Hsource_decode HC Hdecode Hexecute Hfp Hboundary
    Hwait Hnone Hmatched Hpmm Hcanonical Hepc Hsd Htrap Hrun.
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
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  set (sampled := sample_retirement_state s_irq).
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hrun)
    as (observed & executed & t_active & Hactive).
  set (instruction := scalar_sail_fp_store fmt imm rs src).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction false t_irq [] t_fetch
    observed executed t_active HC Hdecode Hexecute Hirq Hreenter Hsail_fetch Hlanding Hactive)
    as (outcome & t_exec & Hexec & Hexit).
  assert (HS_entry : @eq_vec 1 (Sail._get_Misa_S
    (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true).
  { unfold entry, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetched_misa. exact HS. }
  set (postfetch := set_icache (set_tlb h tlb1) ic1) in Hpostfetch.
  destruct (Hcanonical entry Hpostfetch Hentry_cache Hentry_controls Hentry_pmm HS_entry Hentry_clint Hentry_mhartid)
    as (mid & tlb2 & exception & data_txns & t_canonical & Hshape & Hkind & Hstore_empty &
      Hdata_bus & Hdata & Hdata_cache & Hclint_body & Hdata_frame & Hcanonical_exec).
  set (h_data := set_tlb postfetch tlb2) in *.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hcanonical_exec)
    as (Hoffset & -> & _).
  set (ctx := scalar_address_exception_context exception fault_va).
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg mid) ctx (sail_pc mid) va)
    as (reported & Hreported & Hreported_label).
  pose proof (eq_trans Hoffset Hreported) as Houter.
  rewrite Houter in Hexit. subst observed.
  assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (sail_exception_outcome reported)).
  { eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
  rewrite Hreported_label in Hfault. unfold ctx in Hfault.
  rewrite (scalar_address_exception_outcome exc exception fault_va Hkind) in Hfault.
  destruct (Htrap Hfault) as [Hmachine Hvec].
  set (trapped := apply_trap h_data false (exception_code exc) fault_va).
  assert (Htrap_buf : hart_sbuf trapped = []).
  { unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
    destruct (_ && _)%bool; exact Hempty. }
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false (exception_code exc) fault_va) (fetch_txns ++ data_txns)) trapped sys_after).
  { pose proof (scalar_source_fp_store_fault_from_served_data_at cfg irqs mtime bus h sys sys sys_after sys_after
      fmt rs src (sext64 imm) (zext32 half) 2 tlb1 ic1 tlb2 [] fetch_txns data_txns exc fault_va Hwait Hnone Hempty Hfp
      Hsource_fetch Hstore_empty Hfetch_route Hdata_bus) as Hsource.
    assert (Hdata_buf : hart_sbuf h_data = []) by exact Hempty.
    pose proof (IrqEquivActive.set_sbuf_nil_of_empty h_data Hdata_buf) as Hdata_clean.
    change (bus_txns_step bus (scalar_drain_txns (hart_sbuf
      (apply_trap (set_sbuf h_data []) false (exception_code exc) fault_va))) sys_after sys_after ->
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
        (mkHartMacroObservation (HTrap false (exception_code exc) fault_va)
          ((fetch_txns ++ data_txns) ++ scalar_drain_txns (hart_sbuf
            (apply_trap (set_sbuf h_data []) false (exception_code exc) fault_va))))
        (set_sbuf (apply_trap (set_sbuf h_data []) false (exception_code exc) fault_va) []) sys_after)
      in Hsource.
    rewrite Hdata_clean in Hsource. fold trapped in Hsource.
    rewrite Htrap_buf, app_nil_r in Hsource.
    assert (Hdrain : bus_txns_step bus (scalar_drain_txns []) sys_after sys_after) by constructor.
    specialize (Hsource Hdrain).
    replace (set_sbuf trapped []) with trapped in Hsource; [exact Hsource|].
    clear - Htrap_buf. destruct trapped; cbn in *; subst; reflexivity. }
  assert (Hframe : forall r, r <> sail_tlb_reg ->
    r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r mid = ST.register_lookup r s).
  { intros r Htlb Hmsip Hcmp Htime Hpc Hinc Hmip_reg.
    unfold entry, put_sail_nextpc in Hdata_frame.
    rewrite Hdata_frame, register_lookup_set_other, Hfetch_frame,
      sample_retirement_lookup_other by assumption.
    unfold s_irq, sail_mip_before_callback. now apply register_lookup_set_other. }
  assert (Hmid_control_frame : scalar_board_controls_preserved s mid).
  { intros r Hin. apply Hframe;
      unfold scalar_board_control_registers in Hin;
      cbn [In] in Hin; destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; (discriminate || reflexivity). }
  assert (Hbody_devices : R_sail_board_devices sys_after mid).
  { constructor; [exact Hclint_body|].
    pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary_initial) as [_ Hsignals].
    change (R_sail_sig (sys_sig sys) mid).
    unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) mid).
  { apply (scalar_software_mip_frame_congr cs _ s_irq mid); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, SailIrqUpdate.r_mip.
      unfold entry, put_sail_nextpc in Hdata_frame.
      rewrite Hdata_frame, register_lookup_set_other, Hfetch_frame by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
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
    (scalar_source_board_tick (scalar_source_board trapped sys_after ram))).
  { 
    assert (Hstep : board_hart_step board 0%nat sys h
      (HBus (fetch_txns ++ data_txns)) trapped).
    { assert (Hclean : set_sbuf h_data [] = h_data).
      { apply IrqEquivActive.set_sbuf_nil_of_empty. exact Hempty. }
      unfold trapped. rewrite <- Hclean at 1.
      change (hart_step_direct cfg irqs mtime h
        (HBus (fetch_txns ++ data_txns))
        (apply_trap (set_sbuf (set_icache (set_tlb h tlb2) ic1) [])
          false (exception_code exc) fault_va)).
      eapply (@StepUsing_FP_StoreFault _ translate_addr_direct HartEvent
        (fun _ ev => ev)).
      - exact Hwait.
      - exact Hnone.
      - exact Hsource_fetch.
      - exact Hfp.
      - now rewrite Hempty. }
    assert (Hroute : bus_txns_step (bus_route_step board (MasterHart 0))
      (fetch_txns ++ data_txns) sys sys_after).
    { eapply bus_txns_step_append; [exact Hfetch_route|exact Hdata_bus]. }
    eapply rt_trans with (y := scalar_source_board trapped sys_after ram).
    - apply rt_step.
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := sys_after); [|exact Hstep|exact Hroute].
      exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary_initial).
    - apply rt_step. apply Sys_ClintTick. }
  destruct (scalar_exact_board_clint_store_trap_finalize_with_controls
    0x80000000 sys clint_written h h_data s s_irq mid step_no exc exception fault_va (ST.Virtaddr va)
    reported _ t_update t_active Hboundary_initial Hbody_mhartid Hkind Hdata Hwait Hbody_devices Hbody_mip
    Hdata_cache Hmid_control_frame Hbody_res HS_body Hepc Hsd Hmachine Hvec Hupdate Hirq_active
    (eq_sym Hreported) Hactive Hschedule)
    as (expected & expected_trace & Hmacro_final & Hobs_final & Hround & Hboundary_final & Hcontrols_final).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hmacro_final)
    as (Hwaiting' & Hfinal' & Hmem' & Htrace').
  subst final.
  exists trapped, data_txns. cbn zeta.
  split; [exact Hfault|].
  split; [exact Hshape|]. split; [exact Hsource|]. split; [exact Hwaiting'|]. split; [exact Hmem'|].
  split; [exact Hround|]. split; [exact Hboundary_final|].
  split; [exact Hcontrols_final|].
  unfold trapped, apply_trap, take_trap, h_data, postfetch. cbn beta zeta.
  destruct (_ && _)%bool; reflexivity.
Qed.

Theorem scalar_exact_board_observed_rvc_fp_store_from_routed_written_clint_fault `{FloatOps}
    sys h s step_no half fmt rs src (imm : bv 12) compressed exc fault_va (clint_written : ClintState) (data_shape : list BusTxn -> Prop)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause target :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_after := mem in
  let sys_after := BuildSysState (sys_harts sys) rom ram clint_written
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) in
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
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception exc exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w
        (word_to_le_bytes w (read_freg h src)) data_txns (StoreFault exc fault_va [] tlb2) /\
      bus_txns_step bus data_txns sys sys_after /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      R_clint_hart_zero clint_written body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) t_read) ->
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
    let sys_final := scalar_source_board_tick (scalar_source_board trapped sys_after ram) in
    cause = exception_code exc /\ target = fault_va /\ data_shape data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false cause target) (fetch_txns ++ data_txns)) trapped sys_after /\
    waiting = false /\ final_mem = mem_after /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final trapped final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final trapped final /\
    scalar_board_controls_preserved s final /\
    hart_icache trapped = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem mem_after sys_after bus cs priv eff w va
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpmm
    Hcanonical Hepc Hsd Htrap Hrun Hobserved.
  assert (Hcause : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false (exception_code exc) fault_va) -> cause = exception_code exc /\ target = fault_va).
  { intro Hfault.
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault)
      as Hsame.
    now injection Hsame. }
  destruct (scalar_exact_board_observed_rvc_fp_store_from_routed_written_clint_fault_classified
    sys h s step_no half fmt rs src imm compressed exc fault_va clint_written data_shape
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
    Hsource_decode HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatched Hpmm
    Hcanonical Hepc Hsd (fun Hfault => Htrap exc (proj1 (Hcause Hfault))) Hrun)
    as (trapped & data_txns & Hfault & Hshape & Hsource & Hwaiting & Hmemory &
      Hclock & Hnext & Hcontrols & Hcache).
  destruct (Hcause Hfault) as [-> ->].
  exists trapped, data_txns.
  exact (conj eq_refl (conj eq_refl (conj Hshape (conj Hsource (conj Hwaiting
    (conj Hmemory (conj Hclock (conj Hnext (conj Hcontrols Hcache))))))))).
Qed.
