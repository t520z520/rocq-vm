(** * Match a compressed STORE trap after a successful low fragment *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull IrqEquivSourceMipBridge
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessStoreMacro ScalarAccessStoreTrapMacro ScalarAccessExecuteStore StoreBuffer IrqEquivActive
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveStore
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFault ScalarAccessSv39PageFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism JumpAlignment
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessActiveRvcInversion ScalarAccessSourceStoreTrapLength
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessPmaRangeComposition ScalarAccessBoardExactPmaLoadBoardFinishLength SigEquiv.
From RocqVMProofs.SailEquiv Require SailIrqUpdate ScalarAccessBoardExactPmaDataTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_compressed_split_store_high_translation_trap_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half
    tlb ic pa_low mid_tlb first exc fetch_bus walk_low walk_high fetched t_fetch
    waiting actual_final actual_mem actual_trace cause trap_value :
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
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let instruction := rvc_store_instruction encoding in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let data_bus := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h mid_tlb) ic in
  let htrap := apply_trap h_data false code va_high in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys mid_ram) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_store_bits half ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting actual_final actual_mem actual_trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting actual_trace (HTrap false cause trap_value) ->
  HTrap false cause trap_value = HTrap false code va_high /\
  waiting = false /\ actual_mem = mid_mem /\
  Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va_high) (fetch_bus ++ data_bus)) htrap mid_ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap actual_final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap actual_final /\
    scalar_board_controls_preserved s actual_final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     (forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr) ->
     icache_byte_matches_ram mid_ram (hart_icache htrap)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff encoding w rs1 rs2 imm instruction redirected
    va width second va_high len_low bytes low_bytes mid_ram mid_mem data_bus code delegated vec
    h_read h_data htrap sys_final Hinvariant Hform Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high
    Hwalk_low Hwalk_high Hallow_low Hrange_low Hepc Hsd Hmachine Hvec Hactual Hobserve.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  pose proof (proj1 Hreplay) as Hcache_fetch_source.
  destruct Hreplay as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)) in Hmisa_reg.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode_source & Hdecode_run & Hredirect).
  rewrite Hdecode_source in Hsource_fetch.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched body tlb ic Hirq_rel Hfetch_frame
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hentry_frame : scalar_fetch_data_reg_frame sample body).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - apply scalar_fetch_data_reg_frame_nextpc. }
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hentry_frame) as Hbody_frame.
  pose proof (scalar_board_sampled_data_register_frame s body Hentry_frame) as Hbody_regs.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hbody_regs by (reflexivity || discriminate). exact HS. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read body rom ram AccStore
    va walk_low pa_low mid_tlb Hbody Hbody_cache Hbody_paging Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsrc_low Hwalk_low)
    as (mid & t_low & Hrun_low & Hmid & Hmid_cache & Hframe_low).
  change (R_hart h_data mid) in Hmid.
  assert (Hmid_entry_frame : scalar_fetch_data_reg_frame sample mid).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := body).
    - exact Hentry_frame.
    - intros r Htlb _. exact (Hframe_low r Htlb). }
  pose proof (scalar_board_controls_from_sampled_data_frame s mid Hmid_entry_frame) as Hmid_frame.
  pose proof (scalar_board_sampled_data_register_frame s mid Hmid_entry_frame) as Hmid_regs.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hmid_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  destruct (ScalarAccessBoardExactPmaDataTranslationTrap.scalar_exact_board_data_translation_fault
    h_data mid rom mid_ram AccStore va_high walk_high exc Hmid Hmid_cache Hmid_controls
    Hpaging Hsatp Hlegal Sv39PermStore Hsrc_high Hwalk_high)
    as (t_high & context & fault & Hrun_high & _ & Hbits & Hva & _ & Hfault & tag & Hctx).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault context va_high Hwalk_bits Hva) as [Htag _].
  rewrite Hctx in Htag.
  change (tag = scalar_fault_type false (scalar_sv39_is_page_fault fault)) in Htag.
  set (exception := scalar_fault_type false (scalar_sv39_is_page_fault fault)).
  assert (Hkind : scalar_address_exception exc exception).
  { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
  rewrite Hctx, Htag in Hrun_high.
  fold exception in Hrun_high.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tp & Hinfo & Haddress & Hactive_paging).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hactive_paging.
  rewrite Htranslation_active in Hactive_paging.
  set (payload := scalar_store_payload w (read_xreg h rs2)).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hpayload.
  fold payload in Hpayload. fold bytes in Hpayload.
  assert (Hrun_high' : sail_run handle
    (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Err (scalar_address_exception_context exception va_high, tt))
    (mid, mid_mem) t_high).
  { exact Hrun_high. }
  unfold mid_mem, mid_ram, low_bytes in Hrun_high'.
  rewrite <- Hpayload in Hrun_high'.
  destruct (scalar_exact_board_two_fragment_store_high_translation_fault
    0x80000000 cs priv tlb mid_tlb body mid mid rom ram va pa_low w first ai payload exc exception
    walk_low walk_high tp t_low t_high Hsize Hmisalign Hfirst Hsplit Htranslation_active eq_refl
    Hactive_paging Hsrc_low Hwalk_low Hrun_low
    (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls)
    (R_hart_pmp _ _ Hmid) Hlegal Hallow_low Hrange_low Hsrc_high
    ltac:(cbn zeta; rewrite Hpayload; exact Hwalk_high) Hkind Hrun_high')
    as (twrite & Hstore & _ & Hdata_bus & Hdata_ok & _ & Hvirtual).
  rewrite Hpayload in Hstore, Hdata_bus, Hdata_ok, Hvirtual.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting actual_final actual_mem actual_trace cause trap_value
    Hinvariant Hactual Hobserve)
    as (_ & observed & executed & t_irq_actual & t_dispatch_actual & tbody & observed_fetch_bus &
      observed_source & observed_fetch & observed_tlb & observed_fetched & observed_t_fetch &
      _ & _ & Hdispatch_actual & Hactive & _ & Houtcome & _ & _).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sample mem fetched half instruction redirected false t_dispatch_actual [] t_fetch observed executed
    tbody HC Hdecode_run Hredirect Hdispatch_actual Hreenter Hsail_fetch Hlanding Hactive)
    as (result & t_exec & Hexec & Hobs).
  destruct (sail_rX_bits_runs reject_effects body rs2) as [tread HrX].
  rewrite <- (R_hart_xregs h_read body Hbody rs2) in HrX.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ HrX) as Hread.
  destruct (sail_execute_store_trap_from_virtual handle
    ltac:(intros T e [regs physical]; reflexivity) imm (ST.Regidx rs1) (ST.Regidx rs2) w
    (read_xreg h rs2) ai (ST.Virtaddr va) (ST.register_lookup sail_priv_reg mid)
    (scalar_address_exception_context exception va_high) (sail_pc mid)
    (body, mem) (body, mem) (body, mem) (mid, mid_mem) tread ti ta twrite
    Hread Hinfo Haddress Hvirtual) as (reported & Hexpected_exec & Hreported_label & Hoffset).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hexpected_exec)
    as (Hresult & Hexecuted & _).
  subst result executed. rewrite Hobs in Hactive, Houtcome.
  assert (Hlabel : HTrap false cause trap_value = HTrap false code va_high).
  { change (Some (sail_exception_outcome reported) = Some (HTrap false cause trap_value)) in Houtcome.
    rewrite Hreported_label, (scalar_address_exception_outcome exc exception va_high Hkind) in Houtcome.
    now inversion Houtcome. }
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_bus) ram mid_ram).
  { exact (bus_txns_step_append bus fetch_bus data_bus ram ram mid_ram Hfetch_bus Hdata_bus). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
    va w bytes data_bus (StoreFault exc va_high [] mid_tlb)).
  { rewrite Hempty. exact Hstore. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hdata_empty. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_data []) false code va_high))) mid_ram mid_ram).
  { rewrite (set_sbuf_nil_of_empty h_data Hdata_empty).
    change (bus_txns_step bus (map drain_txn (hart_sbuf htrap)) mid_ram mid_ram).
    rewrite Htrap_empty. constructor. }
  pose proof (scalar_source_store_fault_macro_at_length cfg translate_addr_direct irqs mtime h ram mid_ram mid_ram bus
    w imm rs1 rs2 2 (zext32 half) tlb ic mid_tlb fetch_bus data_bus exc va_high []
    Hempty Hwait Hnone Hsource_fetch Hsource_store Hbus Hdrain) as Hsource.
  change (set_icache (set_tlb h mid_tlb) ic) with h_data in Hsource.
  rewrite (set_sbuf_nil_of_empty h_data Hdata_empty) in Hsource.
  change (apply_trap h_data false (exception_code exc) va_high) with htrap in Hsource.
  rewrite (set_sbuf_nil_of_empty htrap Htrap_empty), Htrap_empty, app_nil_r in Hsource.
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ data_bus)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va_high) (fetch_bus ++ data_bus)) mid_ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hbody_devices : R_sail_board_devices sys mid).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals].
    constructor.
    - constructor; rewrite (Hmid_regs _) by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !(Hmid_regs _) by (reflexivity || discriminate). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) mid).
  { apply (scalar_software_mip_frame_congr cs _ s_irq mid); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hframe_low by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) mid).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg mid = hart_reservation h).
    rewrite (Hmid_regs sail_reservation_addr_reg) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_mid : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa mid))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) mid))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Hframe_low by discriminate. }
  assert (Hmid_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0).
  { rewrite (Hmid_regs (ST.R_bitvector_64 ST.mhartid)) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram_with_controls
    0x80000000 sys h h_data s s_irq mid mid_ram step_no exc exception va_high (ST.Virtaddr va) reported
    _ t_irq tbody Hboundary Hmid_mhartid Hkind Hmid Hwait Hbody_devices Hbody_mip
    Hmid_cache Hmid_frame Hbody_res HS_mid Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hobserved & Hround & Hfinal & Hfinal_controls).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hsail)
    as (Hwaiting & Hend & Hmemory & _).
  subst final.
  split; [exact Hlabel|]. split; [exact Hwaiting|]. split; [exact Hmemory|].
  split; [exact Hdata_ok|]. split; [exact Hsource|].
  split; [exact Hround|]. split; [exact Hfinal|]. split; [exact Hfinal_controls|].
  intros Hcoherent Hdisjoint.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h ram fetch_bus 2 (zext32 half) (decode16 half) tlb ic ram Hsize Hcoherent
    Hcache_fetch_source Hfetch_bus)) as Hcache_fetch.
  assert (Hic : hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); reflexivity. }
  rewrite Hic. intros addr b Hhit.
  assert (Hlength : Z.of_nat (length low_bytes) = first).
  { unfold low_bytes, len_low, bytes. rewrite length_firstn, length_word_to_le_bytes.
    replace (width_bytes w) with (Z.to_nat width) by (destruct w; reflexivity).
    rewrite Nat.min_l by (apply Z2Nat.inj_le; lia).
    apply Z2Nat.id. lia. }
  unfold mid_ram. rewrite mem_write_bytes_frame.
  - exact (Hcache_fetch addr b Hhit).
  - rewrite Hlength. unfold sail_physical_byte_range in Hrange_low.
    apply bool_decide_eq_true_1 in Hrange_low.
    assert (Hlen : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
    change (0x80000000 <= bv_unsigned pa_low /\
      bv_unsigned pa_low + Z.of_nat len_low <= 0x100000000) in Hrange_low.
    rewrite Hlen in Hrange_low.
    change (bv_unsigned pa_low + first < 18446744073709551616). lia.
  - rewrite Hlength. exact (Hdisjoint addr b Hhit).
Qed.
