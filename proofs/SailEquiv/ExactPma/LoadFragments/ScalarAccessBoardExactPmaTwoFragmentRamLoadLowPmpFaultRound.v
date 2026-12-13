(** * Matched and sampled replay of a split LOAD denied by low-fragment PMP *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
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
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFault
  ScalarAccessBoardExactPmaSingleFragmentRamLoadPmpDenial
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_paged_load_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic pa fault tlb_data first fetch_bus walk fetched t_fetch :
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
  let target := scalar_fault_address va pa fault in
  let code := exception_code ExcLoadAccessFault in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code target in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (w = W8 -> signed = true) ->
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
  ((0 < first < width /\
    @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ is_aligned va w = false /\
    scalar_virtual_ranges true va w = [(va, width_bytes w)])) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists reads prefix_len final trace,
    let data_bus := walk ++ reads in
    Forall scalar_ram_load_store_success data_bus /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= Z.to_nat first)%nat /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    target code delegated vec h_read h_data htrap sys_final Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hplan Htranslation_active Htranslation Hrange Hdenied Hwalk
    Hepc Hsd Hmachine Hvec.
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
  destruct Hreplay as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by exact Hwidth.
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
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read body rom ram AccLoad
    va walk pa tlb_data Hbody Hbody_cache Hbody_paging Sv39PermLoad
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Htranslation Hwalk)
    as (translated & t_data & Hdata_run & Htranslated & Htranslated_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame Htranslate_frame) as Htranslated_frame.
  assert (Htranslated_controls : scalar_exact_board_sv39_controls 0x80000000 translated).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Htranslated_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem false w rs imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tp & Hinfo & Haddress & Hactive_paging).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hactive_paging.
  rewrite Htranslation_active in Hactive_paging.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp))
    as [tpost Hpost].
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) tpost) in Hpost.
  rewrite Htranslation_active in Hpost.
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  pose proof (scalar_exact_board_sv39_pma _ _ Htranslated_controls) as Htable.
  pose proof (scalar_exact_board_sv39_htif _ _ Htranslated_controls) as Hhtif.
  pose proof (R_hart_pmp _ _ Htranslated) as Hpmp.
  assert (Hmemory : exists reads prefix_len tread,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb_data) /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= Z.to_nat first)%nat /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (body, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_Load_Access_Fault tt) target, sail_pc translated)))
      (translated, mem) tread).
  { destruct Hplan as [(Hfirst & Hsplit) | (Hfirst & Hmisaligned & Hsingle)].
    - exact (scalar_exact_board_two_fragment_load_low_pmp_denied
        0x80000000 cs priv tlb tlb_data body translated rom ram va pa fault w first ai walk
        tp t_data tpost Hsize Hfirst Hsplit Htranslation_active Htable Hhtif eq_refl Hgva
        Hpmp Hlegal Hrange Hdenied Htranslation Hwalk Hactive_paging Hdata_run Hpost).
    - assert (Hlen : Z.to_nat first = width_bytes w).
      { rewrite Hfirst. unfold width, width_bytes_Z. apply Nat2Z.id. }
      rewrite Hlen in Hrange, Hdenied |- *.
      exact (scalar_exact_board_single_fragment_load_pmp_denied
        0x80000000 cs priv tlb tlb_data body translated rom ram va pa fault w ai walk
        tp t_data tpost Hsize Hmisaligned Hsingle Htranslation_active Htable Hhtif eq_refl Hgva
        Hpmp Hlegal Hrange Hdenied Htranslation Hwalk Hactive_paging Hdata_run Hpost). }
  destruct Hmemory as (reads & prefix_len & tread & Hload & Hdata_bus & Hdata_ok &
    Hbytes & Hprefix & Hvirtual).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_load_trap_from_virtual board sample mem fetched mem body translated mem
    step_no w signed imm rs rd false t_dispatch [] t_fetch ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) (scalar_address_exception_context (ST.E_Load_Access_Fault tt) target)
    (sail_pc translated) ti ta tread
    Hwidth Hdispatch Hreenter Hsail_fetch Hlanding Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  set (data_bus := walk ++ reads).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_bus) ram ram).
  { exact (bus_txns_step_append bus fetch_bus data_bus ram ram ram Hfetch_bus Hdata_bus). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
    va w data_bus (LoadFault ExcLoadAccessFault target tlb_data)).
  { rewrite Hempty. exact Hload. }
  pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
    w imm signed rs rd raw tlb ic tlb_data fetch_bus data_bus ExcLoadAccessFault target
    Hempty Hwait Hnone Hsource_fetch Hsource_load Hbus) as Hsource.
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ data_bus)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) ram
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
  assert (HS_translated : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) translated))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Htranslate_frame by discriminate. }
  assert (Htranslated_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset
    0x80000000 sys h h_data s s_irq translated step_no ExcLoadAccessFault (ST.E_Load_Access_Fault tt)
    target (ST.Virtaddr va) reported _ t_irq tbody Hboundary Htranslated_mhartid ltac:(constructor)
    Htranslated Hwait Hbody_devices Hbody_mip Htranslated_cache Htranslated_frame Hbody_res
    HS_translated Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hobserved & Hround & Hfinal).
  exists reads, prefix_len, final, trace.
  exact (conj Hdata_ok (conj Hbytes (conj Hprefix
    (conj Hsource (conj Hsail (conj Hobserved (conj Hround Hfinal))))))).
Qed.

Theorem scalar_exact_board_two_fragment_load_low_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic pa fault tlb_data first fetch_bus walk fetched t_fetch :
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
  let target := scalar_fault_address va pa fault in
  let code := exception_code ExcLoadAccessFault in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code target in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (w = W8 -> signed = true) ->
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
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists reads prefix_len final trace,
    let data_bus := walk ++ reads in
    Forall scalar_ram_load_store_success data_bus /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= Z.to_nat first)%nat /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    target code delegated vec h_read h_data htrap sys_final Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hfirst Hsplit Htranslation_active Htranslation Hrange Hdenied Hwalk
    Hepc Hsd Hmachine Hvec.
  exact (scalar_exact_board_paged_load_pmp_fault_from_fetch sys h s step_no w signed imm rs rd
    tlb ic pa fault tlb_data first fetch_bus walk fetched t_fetch Hwidth Hboundary Hwait Hnone Hfetch_ok
    Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm (or_introl (conj Hfirst Hsplit))
    Htranslation_active Htranslation Hrange Hdenied Hwalk Hepc Hsd Hmachine Hvec).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_two_fragment_load_low_pmp_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w signed rd rs delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Load w signed rd rs delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := bv_add (read_xreg h rs) delta in
      let width := width_bytes_Z w in
      let room := 4096 - bv_unsigned va mod 4096 in
      translation_active cs eff = true /\
      room < width /\
      exists pa fault tlb_data walk,
        translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat room) = true /\
        scalar_first_denied
          (scalar_physical_checks cs eff AccLoad pa (Z.to_nat room) pma_ram_attrs) = Some fault /\
        bus_txns_step bus walk (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_two_fragment_load_low_pmp_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_two_fragment_load_low_pmp_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hpaged & Hcross & pa & fault & tlb_data & walk & Htranslation & Hrange & Hdenied & Hwalk).
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth_valid).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  change (room < width) in Hcross.
  assert (Hroom : 0 < room < width).
  { split; [|exact Hcross].
    unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hbytes_width : 1 <= width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (room, width - room)).
  { pose proof (sail_scalar_page_split va width Hbytes_width) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_exact_board_two_fragment_load_low_pmp_fault_from_fetch sys h s (input_step_no i)
    w signed imm rs rd tlb ic pa fault tlb_data room txns walk
    fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective Hroom Hsplit Hpaged Htranslation Hrange Hdenied Hwalk Hepc Hsd (fun _ => Hnonguest)
    (Hvec (exception_code ExcLoadAccessFault)))
    as (reads & prefix_len & final & trace & _ & _ & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (target := scalar_fault_address va pa fault).
  set (h' := apply_trap (set_icache (set_tlb h tlb_data) ic) false (exception_code ExcLoadAccessFault) target).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h (sys_ram sys) txns 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hcache.
Qed.

End Replay.
