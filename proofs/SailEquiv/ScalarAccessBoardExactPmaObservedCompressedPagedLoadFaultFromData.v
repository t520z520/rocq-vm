(** * Finalize an observed compressed paged LOAD using the reflected data fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv PCBridge ClockBridge FenceEquiv
  MemComposition LrScEquiv SigEquiv ICacheBoundary SailBoardInputs IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull PmpEquiv Sv39EquivWalkRun
  ScalarAccessUpdateMip SailIrqUpdate JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace RamChunks ScalarAccessAlignedVirtualLoad ScalarAccessTranslatedAlignment
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaLoadTranslationErrorReflect
  ScalarAccessBoardExactPmaLoadTranslationContext ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessCounterGates
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessSourceLoadTrapLength ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessActiveRvcInversion
  ScalarAccessExecuteLoadInversion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessPaging
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFault ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_load_observed_fault_from_data `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  (forall outer executed t_exec,
    R_hart h_read entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    hart_scalar_paging_profile h_read ->
    hart_satp_mode_legal h_read ->
    scalar_mstatus_mode_legal (csr_mstatus cs) ->
    scalar_pmm_disabled entry eff ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    sv39_pmp_addresses_legal (csr_pmp cs) ->
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err outer) executed t_exec ->
    exists exc target data_tlb data_txns body exception,
      scalar_address_exception exc exception /\
      outer = Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception target, sail_pc body)) (ST.Virtaddr va) /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc target data_tlb) /\
      bus_txns_step bus data_txns ram ram /\
      Forall scalar_ram_load_store_success data_txns /\
      executed = (body, mem) /\
      R_hart (set_tlb h_read data_tlb) body /\
      R_scalar_direct_translation_cache data_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists exc target data_tlb data_txns,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic1) false (exception_code exc) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code exc) target /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.

Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs rd imm redirected
    va cs priv eff irqs mtime info ai Hinvariant Hform Hmatch Hmachine_pmm Hreflect Hmacro Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hmatch as (Hraw_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetch_cache & Hfetch_frame).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (t_update & Hupdate & _ & Hmip & Hmask).
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    Hinvariant Hmacro Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & Houtcome & _ & _).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hentry_frame : scalar_fetch_data_reg_frame sampled entry).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_controls_from_sampled_data_frame s entry Hentry_frame)
    as Hentry_controls_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame.
    2: exact (scalar_exact_boundary_controls _ _ _ _ Hboundary).
    intros r Hin. apply Hentry_controls_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (Hpmm_eff : scalar_pmm_disabled s eff).
  { exact (Hpmm eff Hmachine_pmm). }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_controls_frame
    Hpmm_eff) as Hentry_pmm.
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  pose proof Hraw_fetch as Hsource_fetch. rewrite Hdecode_source in Hsource_fetch.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_safe.
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hentry_cache & _ & Hlanding).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected false t_dispatch [] t_fetch observed executed
    t_active HC Hdecode_run Hredirect Hdispatch Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (entry, mem) result executed t_exec) by exact Hexec.
  rewrite Hobs in Hactive, Houtcome.
  destruct (sail_execute_load_run_inversion handle imm (ST.Regidx rs) (ST.Regidx rd)
    false w (entry, mem) result executed t_exec Hbody)
    as (read_state & [payload|outer] & t_read & Hread & Hend).
  { destruct Hend as (_ & _ & Hsuccess & _).
    rewrite Hsuccess, (R_hart_active _ _ Hhart Hwait) in Houtcome. discriminate. }
  destruct Hend as (Hresult & Hresult_state & Hresult_trace).
  subst result.
  rewrite <- Hresult_state, <- Hresult_trace in Hread.
  clear Hresult_state Hresult_trace.
  destruct (Hreflect outer executed t_exec Hentry Hentry_cache Hpaging Hsatp Hstatus Hentry_pmm
    Hentry_controls Hlegal Hread) as (exc & target & data_tlb & data_txns & body & exception &
      Hkind & Hoffset & Hload_empty & Hdata_bus & Hdata_safe & Hbody_state & Hdata & Hdata_cache & Hdata_frame).
  subst executed.
  destruct (scalar_split_load_reported_trap (ST.register_lookup sail_priv_reg body)
    (scalar_address_exception_context exception target) (sail_pc body) va)
    as (reported & Hcanonical_offset & Hreported_label).
  rewrite (eq_trans Hoffset Hcanonical_offset) in Hactive, Houtcome.
  assert (Hlabel : HTrap false cause trap_address = HTrap false (exception_code exc) target).
  { change (Some (sail_exception_outcome reported) = Some (HTrap false cause trap_address)) in Houtcome.
    rewrite Hreported_label, (scalar_address_exception_outcome exc exception target Hkind) in Houtcome.
    now inversion Houtcome. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting
    final final_mem trace cause trap_address Hboundary Hwait Hmacro Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
    va w data_txns (LoadFault exc target data_tlb)).
  { rewrite Hempty. exact Hload_empty. }
  assert (Hbus : bus_txns_step bus (fetch_txns ++ data_txns) ram ram).
  { exact (bus_txns_step_append bus fetch_txns data_txns ram ram ram Hfetch_bus Hdata_bus). }
  set (h_data := set_tlb h_read data_tlb).
  set (htrap := apply_trap h_data false (exception_code exc) target).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  pose proof (scalar_source_load_fault_macro_at_length cfg translate_addr_direct irqs mtime h ram ram bus
    w imm true rs rd 2 (zext32 half) tlb1 ic1 data_tlb fetch_txns data_txns exc target
    Hempty Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation (HTrap false (exception_code exc) target)
        (fetch_txns ++ data_txns)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - eapply scalar_hart_ram_macro_trace_routable; [apply Forall_app; now split | exact Hsource]. }
  assert (Hdata_entry_frame : scalar_fetch_data_reg_frame sampled body).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hentry_frame |].
    intros r Htlb _. exact (Hdata_frame r Htlb). }
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hdata_entry_frame)
    as Hmid_control_frame.
  pose proof (scalar_board_sampled_data_register_frame s body Hdata_entry_frame) as Hframe.
  assert (Hbody_devices : R_sail_board_devices sys body).
  { pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Hframe _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Hframe _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, SailIrqUpdate.r_mip.
      rewrite Hdata_entry_frame by discriminate.
      unfold sampled.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) body).
  { pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreserve.
    unfold R_sail_reservation in Hreserve |- *.
    rewrite (Hframe sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreserve. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (Hframe (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_data s s_irq body step_no exc exception target (ST.Virtaddr va) reported info
    t_update t_active Hboundary Hbody_mhartid Hkind Hdata Hwait Hbody_devices Hbody_mip Hdata_cache
    Hmid_control_frame Hbody_res HS_body Hepc Hsd (fun _ => Hgva) (Hvec (exception_code exc))
    Hupdate Hirq_active (eq_sym Hcanonical_offset) Hactive Hschedule)
    as (expected & expected_trace & Hcanonical & _ & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmacro Hcanonical)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst expected expected_trace.
  assert (Htlb : hart_tlb htrap = data_tlb /\ hart_icache htrap = ic1).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; split; reflexivity. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (decode16 half) tlb1 ic1 ram
    Hsize Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  exists exc, target, data_tlb, data_txns.
  refine (conj Hlabel (conj Hsource_fetch (conj Hload (conj Hdata_bus _)))).
  destruct Htlb as [Htlb Hic].
  refine (conj Htlb (conj Hic (conj _ (conj Hwaiting (conj Hmemory (conj Hclock _)))))).
  { rewrite Hlabel. exact Hsource. }
  split; [|exact Hcontrols].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule' _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule').
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)). now rewrite Hic.
Qed.

Theorem scalar_exact_board_compressed_paged_load_observed_fault_from_data `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let info := active_rvc_redirect_info half sampled instruction redirected false in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  translation_active cs eff = true ->
  (forall outer executed t_exec,
    R_hart h_read entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    hart_scalar_paging_profile h_read ->
    hart_satp_mode_legal h_read ->
    scalar_mstatus_mode_legal (csr_mstatus cs) ->
    scalar_pmm_disabled entry eff ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    sv39_pmp_addresses_legal (csr_pmp cs) ->
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err outer) executed t_exec ->
    exists exc target data_tlb data_txns body exception,
      scalar_address_exception exc exception /\
      outer = Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception target, sail_pc body)) (ST.Virtaddr va) /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w data_txns
        (LoadFault exc target data_tlb) /\
      bus_txns_step bus data_txns ram ram /\
      Forall scalar_ram_load_store_success data_txns /\
      executed = (body, mem) /\
      R_hart (set_tlb h_read data_tlb) body /\
      R_scalar_direct_translation_cache data_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists exc target data_tlb data_txns,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic1) false (exception_code exc) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code exc) target /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.

Proof.
  intros rom ram mem s_irq sampled entry h_read encoding instruction w rs rd imm redirected
    va cs priv eff irqs mtime info ai Hinvariant Hform Hmatch Hpaged Hreflect Hmacro Hobserve.
  refine (scalar_exact_board_compressed_load_observed_fault_from_data
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address Hinvariant Hform Hmatch _
    Hreflect Hmacro Hobserve).
  intro Hmachine. change (eff = PrivM) in Hmachine.
  rewrite Hmachine in Hpaged. discriminate.
Qed.
