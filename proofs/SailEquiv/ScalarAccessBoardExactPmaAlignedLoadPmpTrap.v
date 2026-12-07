(** * Exact-PMA board traps and aligned RAM LOAD PMP denial *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessSv39PageFault ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedLoadFrameMacro ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessActiveLoad
  ScalarAccessRoutedTrapMacro ScalarAccessLoadTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessAlignedLoadPmpRun ScalarAccessAlignedPmpDenial
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaVirtualFault ScalarAccessBoardExactPmaAddresses
  ScalarAccessDataPmaAccess
  ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessBoardAmoMisaligned ScalarAccessRetiredMacro ScalarAccessTrappedMacro ScalarAccessMacroObservation
  ScalarAccessSupervisorTrap EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch IrqEquivTrapBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_ordinary_trap_source_frame h code addr :
  let trapped := apply_trap h false code addr in
  hart_tlb trapped = hart_tlb h /\
  hart_reservation trapped = hart_reservation h /\
  csr_mip_sw (hart_csr trapped) = csr_mip_sw (hart_csr h) /\
  sstc_enabled (hart_csr trapped) = sstc_enabled (hart_csr h) /\
  hart_wait trapped = false.
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); repeat split; reflexivity.
Qed.

(** This adapter applies after the instruction body returns an ordinary
    exception. Its source schedule may contain a data walk after fetch. *)
Theorem scalar_exact_board_ordinary_trap_finalize_from_active `{FloatOps}
    ram_size sys h h_body s s_irq body step_no exc exception va info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let cs := hart_csr h_body in
  let priv := hart_priv h_body in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception va in
  let htrap := apply_trap h_body false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target := if delegated then ST.Supervisor else ST.Machine in
  R_scalar_exact_board_boundary ram_size sys h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
  scalar_address_exception exc exception ->
  R_hart h_body body ->
  hart_wait h_body = false ->
  R_sail_board_devices sys body ->
  scalar_mip_software_frame cs body ->
  R_scalar_direct_translation_cache (hart_tlb h_body) body ->
  scalar_board_controls_preserved s body ->
  R_sail_reservation (hart_reservation h_body) body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) (MachineWord.N_to_word 1 1) = true ->
  legalize_epc (hart_pc h_body) = hart_pc h_body ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no) (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body), info))
    (body, mem) tb ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary ram_size sys_final htrap final.
Proof.
  intros board ram handle mem cs priv code ctx htrap sys_final delegated vec target Hboundary Hbody_mhartid
    Hkind Hbody Hwait Hdevices Hsoftware Hcache Hcontrols Hreservation HS Hepc Hsd Hmachine Hvec
    Hirq Hirq_active Hactive Hschedule.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hstart_controls.
  pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as Hzero.
  pose proof (scalar_exact_boundary_misa _ _ _ _ Hboundary) as Hmisa.
  pose proof (scalar_board_clock_filters_preserved s body Hcontrols Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body target Hzero_body)) as Hclock.
  destruct (scalar_address_exception_postlude_agrees board mem h_body body exc exception va
    Hkind Hbody Hwait HS Hepc Hsd Hmachine Hvec Hclock)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hrelated).
  destruct (ScalarAccessBoardAmoMisaligned.scalar_amo_fault_dispatch board mem body handler ctx info th Hhandler)
    as [thandler Hhandler_dispatch].
  destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem body mem
    handler mem (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) info ti tb thandler
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq) Hirq_active
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
    (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler_dispatch)
    Hhandler_active Htrigger) as [trace Hrun].
  set (final := tick_clock_state (interrupt_try_step_state handler)).
  change (R_hart htrap final) in Hrelated.
  assert (Hmacro : sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace).
  { unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  assert (Hobserved : sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va)).
  { refine (sail_scalar_macro_observes_active board step_no false (fun _ => true)
      s mem s_irq mem body mem final mem _ false ti tb trace _ Hirq Hirq_active Hactive Hmacro _).
    exact (f_equal (@Some HartOutcome) (scalar_address_exception_outcome exc exception va Hkind)). }
  destruct (scalar_ordinary_trap_source_frame h_body code va) as (Htlb & Hres & Hsw & Hstce & Hactive_source).
  destruct (scalar_address_trap_board_frame sys htrap ram body priv code va (hart_pc htrap)
    delegated Hdevices) as (Hfinal_dev & Hfinal_controls_body & Hfinal_tlb_body & Hfinal_mip_body).
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) va
     else sync_write_state body (sail_pc body) (Z_to_bv 6 code) va) (hart_pc htrap)) in Hhandler_state.
  rewrite <- Hhandler_state in Hfinal_dev, Hfinal_controls_body, Hfinal_tlb_body, Hfinal_mip_body.
  fold final in Hfinal_dev, Hfinal_controls_body, Hfinal_tlb_body, Hfinal_mip_body.
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. exact (eq_trans (Hfinal_controls_body r Hin) (Hcontrols r Hin)). }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { change (hart_tlb htrap = hart_tlb h_body) in Htlb. rewrite Htlb.
    exact (scalar_direct_cache_lookup_frame (hart_tlb h_body) body final Hfinal_tlb_body Hcache). }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr htrap) final).
  { exact (scalar_software_mip_frame_congr cs (hart_csr htrap) body final Hsw Hstce Hfinal_mip_body Hsoftware). }
  assert (Hround : scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hfinal_controls].
    exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s htrap final ram
      trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hrelated) Hrelated Hfinal_dev Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation htrap) final).
  { unfold R_sail_reservation in Hreservation |- *.
    change (hart_reservation htrap = hart_reservation h_body) in Hres.
    rewrite Hres. unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      [rewrite supervisor_sync_store_state_frame by discriminate |
       rewrite sync_write_state_frame by discriminate]; exact Hreservation. }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      [rewrite supervisor_sync_store_state_frame by discriminate |
       rewrite sync_write_state_frame by discriminate]; exact Hbody_mhartid. }
  exists final, trace. split; [exact Hmacro|]. split; [exact Hobserved|]. split; [exact Hround|].
  constructor.
  - intros hid Hhid.
    change (<[0%nat := htrap]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := htrap]> (sys_harts sys) !! 0%nat = Some htrap). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hrelated).
  - exact Hrelated.
  - exact Hfinal_dev.
  - exact Hfinal_cache.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hstart_controls].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
  - exact Hfinal_mip.
  - now apply R_wfi_boundary_active.
  - exact Hfinal_reservation.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
  - exact Hfinal_mhartid.
Qed.

Theorem scalar_exact_board_aligned_load_protection_trap_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic pa tlb_data fetch_bus walk fetched t_fetch :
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
  let exc := ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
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
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
   pma_check_access cfg pa w AccLoad false false = None) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read h_data htrap sys_final
    Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hprotection Hepc Hsd Hmachine Hvec.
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
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsource_data Hwalk)
    as (translated & t_data & Hdata_run & Htranslated & Hdata_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
    va walk pa tlb_data w Hsource_data Halign) as Hpa.
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame
    Htranslate_frame) as Htranslated_frame.
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Htranslate_frame by discriminate. exact Hbody_pma. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context true false va (Sail.zeros' 5)).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem false w rs imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp))
    as [tpost Hpost].
  assert (Hgva : Sail.access_is_gva ai = false) by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hfault_pair : exists tread,
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va w walk
      (LoadFault exc va tlb_data) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
      (translated, mem) tread).
  { assert (Hcases :
      (pmp_check (csr_pmp cs) eff pa w AccLoad = false /\
       (exists attrs, pma_check_access cfg pa w AccLoad false false = Some attrs)) \/
      pma_check_access cfg pa w AccLoad false false = None).
    { destruct (pma_check_access cfg pa w AccLoad false false) as [attrs|] eqn:Hpma.
      - left. split; [destruct Hprotection; congruence|now exists attrs].
      - now right. }
    destruct Hcases as [[Hdeny [attrs Hallowed]]|Hpma].
    - assert (Hwidth_bytes : 0 < width_bytes_Z w <= 8)
        by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
      destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 translated false pa
        (width_bytes_Z w) Hsize Htranslated_pma Hwidth_bytes) as (tpma & Hpma).
      change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
        pa (width_bytes_Z w) AccLoad false false = Some attrs) in Hallowed.
      assert (Hrun_pma : scalar_data_pma_allows translated false pa (width_bytes_Z w)).
      { exists tpma. cbv beta iota zeta in Hpma. now rewrite Hallowed in Hpma. }
      destruct (sail_aligned_load_pmp_denied_from_board board rom ram cs translated eff pa w
        Hpa Hrun_pma (R_hart_pmp _ _ Htranslated) Hlegal Hdeny) as [tphysical Hphysical].
      assert (Hfault_address : exists trace, sail_run handle
        (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
        (translated, mem) va (translated, mem) trace).
      { destruct (translation_active cs eff) eqn:Hpaged.
        - exists tpost.
          pose proof (sail_scalar_fault_address_paged handle ai va pa pa (translated, mem)
            tpost Hpost) as Hfault.
          unfold scalar_fault_address in Hfault. now rewrite Z.sub_diag, bv_add_Z_0 in Hfault.
        - assert (Hbare : pa = va).
          { inversion Hsource_data; subst; [reflexivity| |].
            all: match goal with
                 | H : translation_active _ _ = true |- _ =>
                   assert (Hnot : translation_active cs eff <> true) by congruence;
                   exact (False_rect _ (Hnot H))
                 end. }
          subst pa. now apply (sail_bare_aligned_load_fault_address board translated mem ai va tpost). }
      destruct Hfault_address as [taddr Hfault_addr].
      destruct (sail_vmem_read_aligned_load_pmp_denied board body translated rom ram va pa w ai
        (translation_active cs eff) tpage t_data tphysical taddr
        Halign ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity) Hpage Hdata_run Hphysical Hfault_addr) as [tread Hvirtual].
      pose proof (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv (hart_sbuf h)
        tlb tlb_data va pa w walk Halign Hsource_data Hdeny) as Hload.
      exists tread. exact (conj Hload Hvirtual).
    - destruct (scalar_exact_pma_virtual_aligned_load_fault 0x80000000 cs priv tlb tlb_data
        body translated rom ram va pa w ai walk tpage t_data tpost
        Hsize Htranslated_pma eq_refl Hgva Halign Hsource_data Hpma Hpage Hdata_run Hpost
        (R_hart_pmp _ _ Htranslated) Hlegal) as (tread & Hload & Hvirtual).
      exists tread. split; [|exact Hvirtual].
      rewrite (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary). exact Hload. }
  destruct Hfault_pair as (tread & Hload & Hvirtual).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_load_trap_from_virtual board sample mem fetched mem body translated mem
    step_no w signed imm rs rd false t_dispatch [] t_fetch ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) ctx (sail_pc translated) ti ta tread
    Hwidth Hdispatch Hreenter Hsail_fetch Hlanding Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc translated)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc translated)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
    w imm signed rs rd raw tlb ic tlb_data fetch_bus walk exc va
    (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccLoad va walk pa tlb_data Hsource_data). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hkind : scalar_address_exception exc (ST.E_Load_Access_Fault tt)) by constructor.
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
  destruct (scalar_exact_board_ordinary_trap_finalize_from_active 0x80000000 sys h h_data s s_irq translated
    step_no exc (ST.E_Load_Access_Fault tt) va _ t_irq tbody Hboundary Htranslated_mhartid
    Hkind Htranslated Hwait Hbody_devices Hbody_mip Hdata_cache Htranslated_frame Hbody_res HS_translated
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal).
  exists final, trace. exact (conj Hsource (conj Hsail (conj Hretired (conj Hround Hfinal)))).
Qed.

Theorem scalar_exact_board_aligned_ram_load_pmp_trap_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic pa tlb_data fetch_bus walk fetched t_fetch :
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
  let exc := ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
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
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  cbv zeta.
  intros Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus
    Hlegal Hpmm Halign Hsource Hwalk Hdeny Hrange Hepc Hsd Hmachine Hvec.
  exact (scalar_exact_board_aligned_load_protection_trap_from_fetch
    sys h s step_no w signed imm rs rd tlb ic pa tlb_data fetch_bus walk fetched t_fetch
    Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal
    Hpmm Halign Hsource Hwalk (or_introl Hdeny) Hepc Hsd Hmachine Hvec).
Qed.
