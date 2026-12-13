(** * Exact matched replay of a split STORE with a high PMP denial *)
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
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalizeRam.
From RocqVMProofs.SailEquiv Require SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch_with_controls `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic pa_low mid_tlb pa_high fault final_tlb first fetch_bus walk_low walk_high fetched t_fetch :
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
  let target := scalar_fault_address va_high pa_high fault in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let data_bus := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code target in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys mid_ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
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
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = Some fault ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) htrap mid_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mid_mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     (forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr) ->
     icache_byte_matches_ram mid_ram (hart_icache htrap)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second va_high len_low len_high target
    bytes low_bytes mid_ram mid_mem data_bus exc code delegated vec h_read h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high
    Hwalk_low Hwalk_high Hallow_low Hrange_low Hrange_high Hdeny_high Hepc Hsd Hmachine Hvec.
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
  unfold raw in Hsource_fetch. rewrite vm_decode_store in Hsource_fetch.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched body tlb ic Hirq_rel Hfetch_frame
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.misa) Hfetch_frame
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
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
  set (h_mid := set_icache (set_tlb h mid_tlb) ic).
  change (R_hart h_mid mid) in Hmid.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp) as Hmid_paging.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_after_translation; [exact Hframe_low|].
    constructor; assumption. }
  destruct Hmid_controls as [Hmid_pma Hmid_htif Hmid_ukte Hmid_sse Hmid_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_mid mid rom mid_ram AccStore
    va_high walk_high pa_high final_tlb Hmid Hmid_cache Hmid_paging Sv39PermStore
    (fun _ => Hmid_ukte) Hmid_sse Hmid_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va_high mid mid_ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hmid_pma)
      (R_hart_pmp _ _ Hmid) Hlegal Hmid_htif) Hsrc_high Hwalk_high)
    as (translated & t_high & Hrun_high & Htranslated & Hdata_cache & Hframe_high).
  change (R_hart h_data translated) in Htranslated.
  assert (Htranslate_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r body).
  { intros r Hneq. rewrite Hframe_high by exact Hneq. exact (Hframe_low r Hneq). }
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame Htranslate_frame)
    as Hdata_frame.
  assert (Hdata_controls : scalar_exact_board_sv39_controls 0x80000000 translated).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hdata_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  set (exception := ST.E_SAMO_Access_Fault tt).
  assert (Hkind : scalar_address_exception exc exception) by constructor.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tp & Hinfo & Haddress & Hactive_paging).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hactive_paging.
  rewrite Htranslation_active in Hactive_paging.
  destruct (sail_scalar_is_vmem_active_board board mid_mem cs eff translated
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp))
    as [tpost Hpost].
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mid_mem) (translation_active cs eff) (translated, mid_mem) tpost) in Hpost.
  rewrite Htranslation_active in Hpost.
  assert (Hgva : Sail.access_is_gva ai = false) by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  set (payload := scalar_store_payload w (read_xreg h rs2)).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hpayload.
  fold payload in Hpayload. fold bytes in Hpayload.
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (pmp_sail_priv eff))
    (mid, mid_mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt))
    (translated, mid_mem) t_high) in Hrun_high.
  unfold mid_mem, mid_ram, low_bytes in Hrun_high, Hpost.
  rewrite <- Hpayload in Hrun_high, Hpost.
  destruct (scalar_exact_board_two_fragment_store_high_pmp_denied
    0x80000000 cs priv tlb mid_tlb final_tlb body mid translated rom ram va pa_low pa_high fault w first ai payload
    walk_low walk_high tp t_low t_high tpost Hsize Hmisalign Hfirst Hsplit Htranslation_active eq_refl Hgva
    Hactive_paging Hsrc_low Hwalk_low Hrun_low Hmid_pma Hmid_htif (R_hart_pmp _ _ Hmid) Hlegal
    Hallow_low Hrange_low Hsrc_high ltac:(cbn zeta; rewrite Hpayload; exact Hwalk_high)
    Hrun_high (scalar_exact_board_sv39_pma _ _ Hdata_controls)
    (scalar_exact_board_sv39_htif _ _ Hdata_controls) (R_hart_pmp _ _ Htranslated)
    Hrange_high Hdeny_high Hpost)
    as (twrite & Hstore & _ & Hdata_bus & Hdata_ok & Hvirtual).
  rewrite Hpayload in Hstore, Hdata_bus, Hdata_ok, Hvirtual.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h sample mem fetched mem body translated mid_mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) (scalar_address_exception_context exception target)
    (sail_pc translated) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_bus) ram mid_ram).
  { exact (bus_txns_step_append bus fetch_bus data_bus ram ram mid_ram Hfetch_bus Hdata_bus). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
    va w bytes data_bus (StoreFault exc target [] final_tlb)).
  { rewrite Hempty. exact Hstore. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hdata_empty. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_data []) false code target))) mid_ram mid_ram).
  { rewrite (set_sbuf_nil_of_empty h_data Hdata_empty).
    change (bus_txns_step bus (map drain_txn (hart_sbuf htrap)) mid_ram mid_ram).
    rewrite Htrap_empty. constructor. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram mid_ram mid_ram bus
    w imm rs1 rs2 raw tlb ic final_tlb fetch_bus data_bus exc target []
    Hempty Hwait Hnone Hsource_fetch Hsource_store Hbus Hdrain) as Hsource.
  change (set_icache (set_tlb h final_tlb) ic) with h_data in Hsource.
  rewrite (set_sbuf_nil_of_empty h_data Hdata_empty) in Hsource.
  change (apply_trap h_data false (exception_code exc) target) with htrap in Hsource.
  rewrite (set_sbuf_nil_of_empty htrap Htrap_empty), Htrap_empty, app_nil_r in Hsource.
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ data_bus)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) mid_ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hbody_devices : R_sail_board_devices sys translated).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched translated Hfetch_frame
      Htranslate_frame Hdev). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) translated).
  { apply (scalar_software_mip_frame_congr cs _ s_irq translated); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Htranslate_frame by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) translated).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg translated = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_mid : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) translated))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Htranslate_frame by discriminate. }
  assert (Hmid_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_after_ram_with_controls
    0x80000000 sys h h_data s s_irq translated mid_ram step_no exc exception target (ST.Virtaddr va) reported
    _ t_irq tbody Hboundary Hmid_mhartid Hkind Htranslated Hwait Hbody_devices Hbody_mip
    Hdata_cache Hdata_frame Hbody_res HS_mid Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hobserved & Hround & Hfinal & Hfinal_controls).
  exists final, trace. split; [exact Hdata_ok|]. split; [exact Hsource|].
  split; [exact Hsail|]. split; [exact Hobserved|]. split; [exact Hround|]. split; [exact Hfinal|]. split; [exact Hfinal_controls|].
  intros Hcoherent Hdisjoint.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h ram fetch_bus 4 raw _ tlb ic ram Hsize Hcoherent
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

Theorem scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic pa_low mid_tlb pa_high fault final_tlb first fetch_bus walk_low walk_high fetched t_fetch :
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
  let target := scalar_fault_address va_high pa_high fault in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn len_low bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let data_bus := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code target in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys mid_ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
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
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high len_high = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa_high len_high pma_ram_attrs) = Some fault ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) htrap mid_ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mid_mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    (icache_byte_matches_ram ram (hart_icache h) ->
     (forall addr b, ic !! addr = Some b ->
       bv_unsigned addr < bv_unsigned pa_low \/ bv_unsigned pa_low + first <= bv_unsigned addr) ->
     icache_byte_matches_ram mid_ram (hart_icache htrap)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second va_high len_low len_high target
    bytes low_bytes mid_ram mid_mem data_bus exc code delegated vec h_read h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high
    Hwalk_low Hwalk_high Hallow_low Hrange_low Hrange_high Hdeny_high Hepc Hsd Hmachine Hvec.
  destruct (scalar_exact_board_two_fragment_store_high_pmp_fault_from_fetch_with_controls
    sys h s step_no w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high fault final_tlb first
    fetch_bus walk_low walk_high fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Hmisalign Hfirst Hsplit Htranslation_active Hsrc_low Hsrc_high Hwalk_low Hwalk_high
    Hallow_low Hrange_low Hrange_high Hdeny_high Hepc Hsd Hmachine Hvec)
    as (final & trace & Hdata_ok & Hsource & Hsail & Hobserved & Hround & Hfinal & _ & Hcache).
  exists final, trace.
  exact (conj Hdata_ok (conj Hsource (conj Hsail (conj Hobserved (conj Hround (conj Hfinal Hcache)))))).
Qed.
