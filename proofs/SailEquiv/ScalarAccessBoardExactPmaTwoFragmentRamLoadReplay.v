(** * Replay a matched LOAD crossing a virtual page boundary *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_two_fragment_load_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb1 ic1 pa_low pa_high mid_tlb tlb2 first fetch_bus walk_low walk_high fetched t_fetch :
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
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := mem_read_bytes ram pa_low len_low ++ mem_read_bytes ram pa_high len_high in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_final := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb2) ic1) rd value)
    (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
  translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high tlb2) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high len_high pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  exists reads_low reads_high final trace,
    let data_bus := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     icache_byte_matches_ram ram (hart_icache h_final)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second va_high len_low
    len_high bytes value h_final sys_final Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high
    Hwalk_low Hwalk_high Hallow_low Hallow_high Hrange_low Hrange_high.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  destruct Hreplay as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch &
    Hfetched & Hfetched_cache & Hfetch_frame).
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by exact Hwidth.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (h_data := set_tlb h tlb1).
  assert (Hbody : R_hart h_data body) by (unfold body; now apply R_hart_put_sail_nextpc).
  pose proof (scalar_paging_registers_from_hart h_data body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb1 body).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_data body rom ram AccLoad
    va walk_low pa_low mid_tlb Hbody Hbody_cache Hbody_paging Sv39PermLoad
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsrc_low Hwalk_low)
    as (mid & t_low & Hrun_low & Hmid & Hmid_cache & Hframe_low).
  set (h_mid := set_tlb h mid_tlb).
  change (R_hart h_mid mid) in Hmid.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hmid_paging.
  pose proof (scalar_board_controls_through_translation s fetched mid Hfetch_frame Hframe_low) as Hmid_frame.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hmid_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  destruct Hmid_controls as [Hmid_pma Hmid_htif Hmid_ukte Hmid_sse Hmid_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_mid mid rom ram AccLoad
    va_high walk_high pa_high tlb2 Hmid Hmid_cache Hmid_paging Sv39PermLoad
    (fun _ => Hmid_ukte) Hmid_sse Hmid_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_high mid ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hmid_pma)
      (R_hart_pmp _ _ Hmid) Hlegal Hmid_htif) Hsrc_high Hwalk_high)
    as (translated & t_high & Hrun_high & _ & Hdata_cache & Hframe_high).
  assert (Htranslate_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r body).
  { intros r Hneq. rewrite Hframe_high by exact Hneq. exact (Hframe_low r Hneq). }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as [Hcycle Hretire].
  destruct (scalar_exact_board_two_fragment_load_macro 0x80000000 sys h s
    fetched mid translated step_no false w signed imm rs rd pa_low pa_high first raw tlb1 ic1 mid_tlb tlb2
    fetch_bus walk_low walk_high t_fetch t_low t_high
    Hwidth Hsize Hrel Hdev Hsoftware (scalar_exact_board_sv39_pma _ _ Hcontrols)
    (scalar_exact_board_sv39_htif _ _ Hcontrols) HS Hwait Hempty Hnone Hsource_fetch Hfetch_bus
    Hsail_fetch Hfetch_frame Hstatus Hbody_paging
    (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm)
    Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high Hwalk_low Hwalk_high
    Hrun_low Hrun_high Hframe_low Hframe_high Hlegal Hallow_low Hallow_high Hrange_low Hrange_high
    Hcycle Hretire)
    as (reads_low & reads_high & final & trace & _ & _ & Hdata_ok & Hsource & Hsail & Houtcome &
      Hrelated & Hend & Hfinal_controls & Hdevices).
  set (data_bus := (walk_low ++ reads_low) ++ (walk_high ++ reads_high)) in *.
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000)
      with (observation := mkHartMacroObservation HRetired (fetch_bus ++ data_bus)); [..|exact Hsource].
    - apply scalar_sail_board_ram_trace_routes.
    - exact Hsingle.
    - exact Hhart0.
    - eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource].
      cbn [macro_bus_trace]. apply Forall_app. exact (conj Hfetch_ok Hdata_ok). }
  assert (Hfinal_tlb : hart_tlb h_final = tlb2).
  { unfold h_final, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_csr : hart_csr h_final = bump_counters true cs).
  { unfold h_final, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Hfinal_tlb, Hend. exact (scalar_ram_load_clock_preserves_direct_cache tlb2 translated rd value Hdata_cache). }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { rewrite Hfinal_csr, Hend.
    exact (scalar_ram_load_preserves_software_mip cs s_irq fetched translated rd value
      (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) Hfetch_frame Htranslate_frame). }
  assert (Hround : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    eapply (scalar_board_macro_execution_from_ram_postlude board step_no sys h s h_final final ram trace);
      [exact Hschedule|exact Hsail|reflexivity|exact Hrelated|exact Hdevices|
       exact Hfinal_cache|exact Hfinal_controls|exact Hfinal_mip]. }
  assert (Hwait_final : R_wfi_boundary h_final final).
  { apply R_wfi_boundary_active. unfold h_final, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { assert (Hkept : hart_reservation h_final = hart_reservation h).
    { unfold h_final, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    unfold R_sail_reservation in *. rewrite Hkept, Hend.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    now rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { rewrite Hend, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    now rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate). }
  exists reads_low, reads_high, final, trace. cbn beta zeta.
  split; [exact Hdata_ok|].
  split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Houtcome|]. split; [exact Hround|]. split.
  2: { split; [exact Hfinal_controls|]. intro Hcoherent.
       pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
         0x80000000 h ram fetch_bus 4 raw _ tlb1 ic1 ram
         Hsize Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
       unfold h_final, retire_to, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch. }
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - reflexivity.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.
