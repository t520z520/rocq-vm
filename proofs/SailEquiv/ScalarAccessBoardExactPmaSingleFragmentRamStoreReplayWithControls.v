(** * Retire a misaligned singleton RAM STORE after exact sampled fetch, retaining controls and outcome *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge RamChunks StoreBuffer
  ScalarAccessPaging ScalarAccessSourceTranslation ScalarAccessSetupPmm ScalarAccessCounterGates
  ScalarAccessBoardExactPmaTranslation Sv39EquivWalkBody FenceEquiv
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaMisalignedRamStoreMacro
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
  ScalarMstatusModePreservation MemComposition Sv39EquivPmpScan TryStepSuccess SeqMacroOutcome BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_single_fragment_ram_store_from_fetch_with_controls `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic pa tlb_data fetch_bus walk fetched fetch_trace :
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
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let sbuf := sbuf_enqueue_bytes_aux pa bytes in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb_data) ic) sbuf)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa bytes in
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
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_bus ++ walk) ++ scalar_drain_txns sbuf)) h_final final_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final
      (mkSailPhysicalMemory rom final_ram) trace /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     (forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr) ->
     icache_byte_matches_ram final_ram (hart_icache h_final)) /\
    scalar_board_controls_preserved s final /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw len bytes sbuf h_ret h_final final_ram sys_final
    Hboundary Hwait Hnone Hfetch_ok Hmatch Hpaging Hsatp Hstatus Hlegal Hpmm Hodd Hsingle Hsrc_translate Hwalk Hallow Hrange.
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
    va walk pa tlb_data Hread Hbody_cache Hprofile Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsrc_translate Hwalk)
    as (translated & t_translate & Htranslate & Htranslated & Hdata_cache & Htranslate_frame).
  assert (Rtrans : R_hart h translated).
  { exact (R_hart_frame_tlb _ _ _ Hbody Htranslate_frame). }
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb_data ic Hirq_rel Hfetchframe
    Htranslate_frame) as (_ & _ & Hread_data & Hnext_data & Hframe_data).
  assert (Hbody_hart : R_hart (set_sbuf (set_icache (set_tlb h tlb_data) ic) []) translated).
  { destruct Hread_data as [Hpc Hx Hp Hmc Hsc Hextra Hcnt Hci Hf Hfcsr Hpmp Hactive Hb].
    destruct Hb. constructor; try assumption. constructor; first [reflexivity | assumption]. }
  assert (Htable_data : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Htranslate_frame by discriminate. exact Hbody_pma. }
  assert (Hhtif_data : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { rewrite Htranslate_frame by discriminate. exact Hbody_htif. }
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetchframe
    Htranslate_frame) as Hdata_frame.
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct (scalar_exact_boundary_clock _ _ _ _ Hboundary) as [Hcy Hir].
    split; unfold s_irq; rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcy Hir].
  destruct (scalar_counter_gates_after_fetch_data cs s_irq translated
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hframe_data) as [Hcycle Hretire].
  destruct (scalar_exact_board_misaligned_ram_store_macro 0x80000000 sys step_no false h s fetched
    body translated w imm rs1 rs2 pa raw tlb ic tlb_data fetch_bus walk fetch_trace ti ta tp t_translate
    t_irq t_dispatch [] false ai Hwait Hempty Hnone Hsize Hirq_rel Hdevices Hirq
    (R_hart_active h s Hhart Hwait) (R_hart_active h s_irq Hirq_rel Hwait) Hdispatch Hreenter
    Hsource Hfetchbus Hfetch Hfetchframe Help Hbody_hart (R_hart_xregs _ _ Hbody_hart)
    (R_hart_xregs _ _ Rtrans) (R_hart_xregs _ _ Hbody) Hnext_data Htranslate_frame
    Hstatus Hprofile HS_body Hpmm_body Hodd Hsingle eq_refl Hinfo Haddress Hpaging_run
    Hsrc_translate Hwalk Htranslate Htable_data Hhtif_data
    (R_hart_pmp _ _ Rtrans) Hlegal Hallow Hrange Hdata_frame Hcycle Hretire)
    as (trace & Hsource_macro & Hsail & Hfinal & Hobserves & Hcontrols_final & Hdevices_final).
  set (final := tick_clock_state (successful_try_step_state translated)).
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation HRetired ((fetch_bus ++ walk) ++ scalar_drain_txns sbuf));
      [..|exact Hsource_macro].
    - apply scalar_sail_board_ram_trace_routes.
    - exact Hsingle_hart.
    - exact Hhart0.
    - eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource_macro].
      cbn [macro_bus_trace]. apply Forall_app. split.
      + apply Forall_app. split; [exact Hfetch_ok|].
        exact (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccStore
          va walk pa tlb_data Hsrc_translate).
      + apply scalar_drain_trace_succeeds. }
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
  2: { split; [|exact (conj Hcontrols_final (Hobserves (R_hart_active h s Hhart Hwait)))].
       intros Hcoherent Hdisjoint.
       pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
         0x80000000 h ram fetch_bus 4 raw _ tlb ic ram Hsize Hcoherent Hsource Hfetchbus)) as Hcoherent_fetch.
       change (icache_byte_matches_ram final_ram ic).
       intros addr b Hhit.
       unfold final_ram.
       assert (Hlength : Z.of_nat (length bytes) = width_bytes_Z w).
       { unfold bytes. rewrite length_word_to_le_bytes. destruct w; reflexivity. }
       rewrite mem_write_bytes_frame.
       - exact (Hcoherent_fetch addr b Hhit).
       - rewrite Hlength. unfold sail_physical_byte_range in Hrange.
         apply bool_decide_eq_true_1 in Hrange.
         change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width_bytes_Z w <= 0x100000000) in Hrange.
         change (bv_unsigned pa + width_bytes_Z w < 18446744073709551616). lia.
       - rewrite Hlength. exact (Hdisjoint addr b Hhit). }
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
