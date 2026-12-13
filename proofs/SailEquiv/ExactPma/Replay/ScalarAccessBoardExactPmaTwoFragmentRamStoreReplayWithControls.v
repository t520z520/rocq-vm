(** * Retire a cross-page RAM STORE while exporting its control frame *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge RamChunks StoreBuffer
  ScalarAccessPaging ScalarAccessSourceTranslation ScalarAccessSetupPmm ScalarAccessCounterGates
  ScalarAccessBoardExactPmaTranslation Sv39EquivWalkBody FenceEquiv
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTwoFragmentRamStore
  ScalarAccessStoreMacro ScalarAccessExecuteStore ScalarAccessOrdinaryTrapState
  ScalarAccessBoardExactPma ScalarAccessBoardControls ScalarAccessBoardScalarSetup
  ScalarAccessAlignedLoadFrameMacro ScalarAccessPointerMask ScalarAccessBoardClockProfile
  ScalarAccessBoardTranslationProfile ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessBoardSoftwareMip ScalarAccessDirectTranslationCache
  ScalarAccessBoardReservationProfile ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardMisaProfile ScalarAccessBoardPostlude ICacheBoundary LrScEquiv WfiBoundary
  ScalarAccessUpdateMip SailBoardInputs IrqEquivTimerProfile ScalarAccessSampledNoIrq
  IrqEquivUpdateFull ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation MemComposition Sv39EquivPmpScan TryStepSuccess SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_two_fragment_ram_store_from_fetch_with_controls `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic pa_low mid_tlb pa_high tlb_data
    first fetch_bus walk_low walk_high fetched fetch_trace :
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
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let high_bytes := skipn len_low bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let sbuf := sbuf_enqueue_bytes_aux pa_high high_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let data_bus := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) sbuf)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes mid_ram pa_high high_bytes in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys final_ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched fetch_trace ->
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
  bus_txns_step bus walk_low ram ram ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb_data) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_bus ++ data_bus) ++ scalar_drain_txns sbuf)) h_final final_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory rom final_ram) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     (forall addr b, ic !! addr = Some b ->
       (bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr) /\
       (bv_unsigned addr < bv_unsigned pa_high \/ bv_unsigned pa_high + second <= bv_unsigned addr)) ->
     icache_byte_matches_ram final_ram (hart_icache h_final)) /\
    scalar_board_controls_preserved s final /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second va_high len_low len_high
    bytes low_bytes high_bytes low_buffer sbuf mid_ram data_bus h_ret h_final final_ram sys_final
    Hboundary Hwait Hnone Hfetch_ok Hmatch Hpaging Hsatp Hstatus Hlegal Hpmm Hodd Hfirst Hsplit Hactive
    Hsrc_low Hwalk_low Hsrc_high Hwalk_high Hallow_low Hallow_high Hrange_low Hrange_high.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle_hart.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hhart0.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hzero.
  pose proof (scalar_exact_boundary_misa _ _ _ _ Hboundary) as Hmisa_supported.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdevices.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS Hdevices Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct Hmatch as (Hsource & Hfetchbus & _ & Hfetch & _ & Hfetch_cache & Hfetchframe).
  unfold raw in Hsource, Hfetch. rewrite vm_decode_store in Hsource.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched body tlb ic Hirq_rel Hfetchframe
    ltac:(intros; reflexivity)) as (Hbody & Help & Hread & Hnext & Hframe).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { eapply scalar_direct_cache_lookup_frame; [|exact Hfetch_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_paging_registers_from_hart h body eff Hbody Hpaging Hsatp) as Hprofile.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_board_data_register_frame s fetched body sail_r_misa Hfetchframe
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetchframe
    ltac:(reflexivity)) as Hbody_frame.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm) as Hpmm_body.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem true w rs1 imm
    Hbody Hstatus Hprofile HS_body Hpmm_body) as (ti & ta & tp & Hinfo & Haddress & Hpaging_run).
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  set (h_read := set_icache (set_tlb h tlb) ic).
  change (R_hart h_read body) in Hread.
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read body rom ram AccStore
    va walk_low pa_low mid_tlb Hread Hbody_cache Hprofile Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsrc_low Hwalk_low)
    as (mid & t_low & Hrun_low & Hmid & Hmid_cache & Hframe_low).
  set (h_mid := set_icache (set_tlb h mid_tlb) ic).
  change (R_hart h_mid mid) in Hmid.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hmid_paging.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_after_translation; [exact Hframe_low|].
    constructor; assumption. }
  destruct Hmid_controls as [Hmid_pma Hmid_htif Hmid_ukte Hmid_sse Hmid_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_mid mid rom mid_ram AccStore
    va_high walk_high pa_high tlb_data Hmid Hmid_cache Hmid_paging Sv39PermStore
    (fun _ => Hmid_ukte) Hmid_sse Hmid_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_high mid mid_ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hmid_pma)
      (R_hart_pmp _ _ Hmid) Hlegal Hmid_htif) Hsrc_high Hwalk_high)
    as (translated & t_high & Hrun_high & Htranslated & Hdata_cache & Hframe_high).
  assert (Htranslate_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r body).
  { intros r Hneq. rewrite Hframe_high by exact Hneq. exact (Hframe_low r Hneq). }
  assert (Rtrans : R_hart h translated).
  { exact (R_hart_frame_tlb _ _ _ Hbody Htranslate_frame). }
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb_data ic Hirq_rel Hfetchframe
    Htranslate_frame) as (_ & _ & Hread_data & Hnext_data & Hframe_data).
  assert (Hbody_hart : R_hart (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) translated).
  { destruct Hread_data as [Hpc Hx Hp Hmc Hsc Hextra Hcnt Hci Hf Hfcsr Hpmp Hactive_data Hb].
    destruct Hb. constructor; try assumption. constructor; first [reflexivity | assumption]. }
  assert (Htable_data : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Htranslate_frame by discriminate. exact Hbody_pma. }
  assert (Hhtif_data : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { rewrite Htranslate_frame by discriminate. exact Hbody_htif. }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct (scalar_exact_boundary_clock _ _ _ _ Hboundary) as [Hcy Hir].
    split; unfold s_irq; rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcy Hir].
  destruct (scalar_counter_gates_after_fetch_data cs s_irq translated
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hframe_data) as [Hcycle Hretire].
  set (payload := scalar_store_payload w (read_xreg h rs2)).
  assert (Hpayload : bv_to_little_endian width 8 (bv_unsigned payload) = bytes).
  { unfold width, payload, bytes. apply scalar_store_payload_agrees. }
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hpaging_run.
  rewrite Hactive in Hpaging_run.
  pose proof (scalar_exact_board_two_fragment_misaligned_ram_store
    0x80000000 cs priv tlb mid_tlb tlb_data body mid translated rom ram va pa_low pa_high w first ai
    payload walk_low walk_high tp t_low t_high Hsize Hodd Hfirst Hsplit Hactive eq_refl Hpaging_run
    Hsrc_low Hwalk_low Hrun_low Hmid_pma Hmid_htif (R_hart_pmp _ _ Hmid) Hlegal
    Hallow_low Hrange_low Hsrc_high) as Hsplit_data.
  set (payload_bytes := bv_to_little_endian width 8 (bv_unsigned payload)).
  change (let low := firstn len_low payload_bytes in
    let high := skipn len_low payload_bytes in
    let before_high := mem_write_bytes ram pa_low low in
    let high_mem := mkSailPhysicalMemory rom before_high in
    let after_high := mem_write_bytes before_high pa_high high in
    let low_sbuf := sbuf_enqueue_bytes_aux pa_low low in
    let high_sbuf := sbuf_enqueue_bytes_aux pa_high high in
    let data_trace := walk_low ++ scalar_drain_txns low_sbuf ++ walk_high in
    bus_txns_step bus walk_high before_high before_high ->
    sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, high_mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (translated, high_mem) t_high ->
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
      scalar_exact_board_pma_regions 0x80000000 ->
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
    R_pmp cs translated ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = None ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
    exists twrite,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w payload_bytes data_trace
        (StoreOk high_sbuf tlb_data) /\
      bus_txns_step bus (scalar_drain_txns low_sbuf) ram before_high /\
      bus_txns_step bus data_trace ram before_high /\
      bus_txns_step bus (scalar_drain_txns high_sbuf) before_high after_high /\
      bus_txns_step bus (data_trace ++ scalar_drain_txns high_sbuf) ram after_high /\
      Forall scalar_ram_load_store_success (data_trace ++ scalar_drain_txns high_sbuf) /\
      sail_run handle
        (Sail.vmem_write_addr (ST.Virtaddr va) width payload (ST.Store ST.Data) ai false false false)
        (body, mem) (Values.Ok true) (translated, mkSailPhysicalMemory rom after_high) twrite)
    in Hsplit_data.
  assert (Hpayload_bytes : payload_bytes = bytes) by exact Hpayload.
  rewrite Hpayload_bytes in Hsplit_data.
  destruct (Hsplit_data Hwalk_high Hrun_high Htable_data Hhtif_data (R_hart_pmp _ _ Rtrans)
    Hallow_high Hrange_high) as (twrite & Hstore & _ & Hdatabus & Hdrain & _ & Hdata_ok & Hwrite).
  assert (Hstore_source : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w bytes data_bus (StoreOk sbuf tlb_data)).
  { rewrite Hempty. exact Hstore. }
  assert (Htranslated_active : ST.register_lookup SailPostlude.sail_hart_state_reg translated = ST.HART_ACTIVE tt)
    by exact (R_hart_active h translated Rtrans Hwait).
  pose proof (R_hart_no_trigger_index h translated Rtrans) as Htrigger.
  destruct (scalar_store_macro_from_virtual board cfg translate_addr_direct irqs mtime h s s_irq fetched
    body translated rom ram ram mid_ram final_ram step_no false w imm rs1 rs2 ai
    false raw tlb ic tlb_data sbuf fetch_bus data_bus t_irq t_dispatch [] fetch_trace ti ta twrite
    Hwait Hnone Hempty Hsource Hstore_source Hfetchbus Hdatabus Hdrain Hirq (R_hart_active h s_irq Hirq_rel Hwait)
    Hdispatch Hreenter Hfetch Help (R_hart_xregs _ _ Hbody) Hinfo Haddress Hwrite
    (R_hart_xregs _ _ Rtrans) Hnext_data Htranslated_active Htrigger)
    as (trace & Hsource_macro & Hsail & _ & _ & Hretired & Hobserves).
  pose proof (Hretired Hbody_hart Hcycle Hretire) as Hfinal.
  pose proof (Hobserves (R_hart_active h s Hhart Hwait)) as Houtcome.
  pose proof (scalar_board_store_preserves_controls s fetched translated Hfetchframe Htranslate_frame)
    as Hcontrols_final.
  assert (Hdevices_final : R_sail_board_devices sys_final (tick_clock_state (successful_try_step_state translated))).
  { apply (scalar_successful_postlude_ticks_board_devices sys translated _ _ _).
    exact (scalar_fetch_data_preserves_board_devices sys s fetched translated
      Hfetchframe Htranslate_frame Hdevices). }
  set (final := tick_clock_state (successful_try_step_state translated)).
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation HRetired ((fetch_bus ++ data_bus) ++ scalar_drain_txns sbuf));
      [..|exact Hsource_macro].
    - apply scalar_sail_board_ram_trace_routes.
    - exact Hsingle_hart.
    - exact Hhart0.
    - eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource_macro].
      cbn [macro_bus_trace]. rewrite <- app_assoc.
      apply Forall_app. split; [exact Hfetch_ok|exact Hdata_ok]. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { exact (scalar_ram_store_clock_preserves_direct_cache tlb_data translated Hdata_cache). }
  pose proof (scalar_ram_store_preserves_software_mip cs s_irq fetched translated
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) Hfetchframe Htranslate_frame) as Hfinal_mip.
  assert (Hround : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hcontrols_final].
    eapply (scalar_board_macro_execution_from_ram_postlude board step_no sys h s h_final final final_ram trace);
      [exact Hschedule|exact Hsail|reflexivity|exact Hfinal|exact Hdevices_final|
       exact Hfinal_cache|exact Hcontrols_final|exact Hfinal_mip]. }
  assert (Hwait_final : R_wfi_boundary h_final final).
  { apply R_wfi_boundary_active. exact Hwait. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { change (ST.register_lookup sail_reservation_addr_reg final = hart_reservation h).
    unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
      Hfetchframe Htranslate_frame) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
      Hfetchframe Htranslate_frame) by (reflexivity || discriminate). exact Hmhartid. }
  exists final, trace. split; [exact Hsource_macro|]. split; [exact Hsail|]. split; [exact Hround|]. split.
  2: { split.
       - intros Hcoherent Hdisjoint.
       pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
         0x80000000 h ram fetch_bus 4 raw _ tlb ic ram Hsize Hcoherent Hsource Hfetchbus)) as Hcoherent_fetch.
       change (icache_byte_matches_ram final_ram ic).
       intros addr b Hhit.
       destruct (Hdisjoint addr b Hhit) as (Houtside_low & Houtside_high).
       assert (Hbytes_length : length bytes = width_bytes w).
       { unfold bytes. apply length_word_to_le_bytes. }
       assert (Hlow_Z : Z.of_nat len_low = first).
       { unfold len_low. apply Z2Nat.id. lia. }
       assert (Hhigh_Z : Z.of_nat len_high = second).
       { unfold len_high. apply Z2Nat.id. unfold second. lia. }
       assert (Hlen_le : (len_low <= width_bytes w)%nat).
       { apply Nat2Z.inj_le. rewrite Hlow_Z. change (first <= width). lia. }
       assert (Hlength_low : Z.of_nat (length low_bytes) = first).
       { unfold low_bytes. rewrite length_firstn, Hbytes_length, Nat.min_l by exact Hlen_le.
         exact Hlow_Z. }
       assert (Hlength_high : Z.of_nat (length high_bytes) = second).
       { unfold high_bytes. rewrite length_skipn, Hbytes_length, Nat2Z.inj_sub by exact Hlen_le.
         rewrite Hlow_Z. reflexivity. }
       assert (Hnowrap_low : bv_unsigned pa_low + first < 18446744073709551616).
       { unfold sail_physical_byte_range in Hrange_low. apply bool_decide_eq_true_1 in Hrange_low.
         change (0x80000000 <= bv_unsigned pa_low /\
           bv_unsigned pa_low + Z.of_nat len_low <= 0x100000000) in Hrange_low.
         rewrite Hlow_Z in Hrange_low. lia. }
       assert (Hnowrap_high : bv_unsigned pa_high + second < 18446744073709551616).
       { unfold sail_physical_byte_range in Hrange_high. apply bool_decide_eq_true_1 in Hrange_high.
         change (0x80000000 <= bv_unsigned pa_high /\
           bv_unsigned pa_high + Z.of_nat len_high <= 0x100000000) in Hrange_high.
         rewrite Hhigh_Z in Hrange_high. lia. }
       unfold final_ram. rewrite mem_write_bytes_frame.
       + unfold mid_ram. rewrite mem_write_bytes_frame.
         * exact (Hcoherent_fetch addr b Hhit).
         * now rewrite Hlength_low.
         * now rewrite Hlength_low.
       + now rewrite Hlength_high.
       + now rewrite Hlength_high.
       - split; [exact Hcontrols_final|exact Houtcome]. }
  constructor.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle_hart.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - reflexivity.
  - exact Hfinal.
  - exact Hdevices_final.
  - exact Hfinal_cache.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hcontrols_final.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - exact Hfinal_mip.
  - exact Hwait_final.
  - exact Hreservation_final.
  - exact (scalar_board_clock_filters_preserved s final Hcontrols_final Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa_supported).
  - exact Hmhartid_final.
Qed.
