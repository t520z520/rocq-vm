(** * Exact board replay when aligned LR is denied by PMP or PMA *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAlignedLoadPmpTrap
  ScalarAccessBoardExactPmaLrPmpTrap ScalarAccessBoardExactPmaLrVirtualPmpFault ScalarAccessBoardExactPmaLrProtectionFault
  ScalarAccessAtomicSourceTranslation
  ScalarAccessLrScRawDecode ScalarAccessLrSetup ScalarAccessLrPmlen ScalarAccessAtomicExecuteFault
  ScalarAccessVirtualRead Sv39EquivAtomicPermission ScalarAccessFetchDataFrame
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ICacheBoundary MacroSchedule SeqMacro StoreBuffer IrqEquivActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_lr_virtual_protection_denied_after_translation
    ram_size cs pre translated rom ram va pa priv aq rl aw ttrans :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va in
  0 < ram_size <= 0x80000000 ->
  scalar_paging_registers cs priv pre ->
  scalar_paging_registers cs priv translated ->
  (translation_active cs priv = false -> pa = va) ->
  is_aligned va w = true ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) priv pa w AccLoad = false \/
   pma_check_access cfg pa w AccLoad true false = None) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv priv))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  exists trace, sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) access ai aq (aq && rl) true)
    (pre, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)))
    (translated, mem) trace.
Proof.
  intros board cfg mem handle w access ai ctx Hsize Hpre Hpost Hbare Halign
    Hpa Hpmp Hlegal Htable Hdeny Htranslate.
  destruct (sail_exact_board_lr_physical_protection_denied ram_size cs translated rom ram pa aw priv aq rl
    Hsize Hpa Hpmp Hlegal Htable Hdeny) as (tread & Hread).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv pre Hpre) as (tpage & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs priv translated Hpost)
    as (tpage_translated & Hpage_translated).
  assert (Hgva : Sail.access_is_gva ai = false) by (destruct priv; reflexivity).
  assert (Haddress : exists taddr,
    sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs priv) eqn:Hmode.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tpage_translated Hpage_translated) as Haddr.
      unfold scalar_fault_address in Haddr. rewrite Z.sub_diag, bv_add_Z_0 in Haddr.
      now exists tpage_translated.
    - rewrite <- (Hbare eq_refl).
      exact (sail_bare_aligned_load_fault_address board translated mem ai pa
        tpage_translated Hpage_translated). }
  destruct Haddress as (taddr & Haddress).
  exact (sail_board_lr_virtual_pmp_denied_from_runs board pre translated mem va pa aw aq rl ai
    (translation_active cs priv) tpage ttrans tread taddr Halign Hgva Hpage Htranslate Hread Haddress).
Qed.

Theorem scalar_exact_board_aligned_lr_protection_trap_from_fetch `{FloatOps}
    sys h s step_no raw aw aq rl (rs rd : reg_id) tlb ic pa tlb_data fetch_bus walk fetched t_fetch :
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
  let va := read_xreg h rs in
  let w := atomic_width_to_access aw in
  let exc := ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_LR aw aq rl rd rs) ->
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
   pma_check_access cfg pa w AccLoad true false = None) ->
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va w exc code delegated vec h_read h_data htrap sys_final
    Hop Hdecode_lr Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hdeny Hepc Hsd Hmachine Hvec.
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
  rewrite Hdecode_lr in Hsource_fetch.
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
  destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_read body rom ram AccLoad
    (ST.LoadReserved (aq, rl, ST.Data)) va walk pa tlb_data Hbody Hbody_cache Hbody_paging (Sv39AtomicPermLR aq rl)
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsource_data Hwalk)
    as (translated & t_data & Hdata_run & _ & Htranslated & Hdata_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
    va walk pa tlb_data w Hsource_data Halign) as Hpa.
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame
    Htranslate_frame) as Htranslated_frame.
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Htranslate_frame by discriminate. exact Hbody_pma. }
  assert (Hbare : translation_active cs eff = false -> pa = va).
  { intro Hbare. inversion Hsource_data; subst; try reflexivity.
    all: assert (Hactive : translation_active cs eff = true) by assumption.
    all: congruence. }
  destruct (sail_exact_board_lr_virtual_protection_denied_after_translation 0x80000000 cs body translated rom ram
    va pa eff aq rl aw t_data Hsize Hbody_paging
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp)
    Hbare Halign Hpa (R_hart_pmp _ _ Htranslated) Hlegal Htranslated_pma Hdeny Hdata_run)
    as (tread & Hvirtual).
  destruct (ScalarAccessBoardExactPmaLrPmpTrap.sail_board_lr_execute_pmp_from_virtual board h_read body translated mem aw aq rl rs rd tread
    Hbody Hbody_paging Hstatus HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm)
    Hvirtual) as (texec & Hexec).
  set (insn := ST.LOADRES (aq, rl, ST.Regidx rs, width_bytes_Z w, ST.Regidx rd)).
  set (ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) va).
  assert (Hdecode : sail_run handle (Sail.ext_decode raw) (fetched, mem) insn (fetched, mem) []).
  { unfold insn, w. rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs Hop Hdecode_lr). constructor. }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sample mem fetched mem fetched mem translated mem step_no raw insn
    false t_dispatch [] t_fetch [] texec
    (outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated))
    Hdispatch Hreenter Hsail_fetch Hdecode Hlanding I Hexec) as (tbody & Hactive).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  assert (Hbuffer : hart_sbuf h = []) by exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary).
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hbuffer. }
    rewrite <- (set_sbuf_nil_of_empty htrap Htrap_empty) at 1.
    replace (fetch_bus ++ walk) with ((fetch_bus ++ walk) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ walk)) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      refine (@StepUsing_AtomicTransOrProtFault H translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus walk 4 raw tlb ic
        (I_LR aw aq rl rd rs) aw rs AccLoad true exc tlb_data Hwait Hnone Hsource_fetch Hbuffer _ Halign _).
      + left. now repeat eexists.
      + right. exists pa. split; [exact Hsource_data|]. split; [exact Hdeny|reflexivity].
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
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

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_lr_protection_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_LR aw aq rl rd rs1) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      exists walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
         pma_check_access cfg pa w AccLoad true false = None)).

Theorem scalar_exact_board_lr_protection_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_lr_protection_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & fetched & tf & Hop & Hdecode &
     Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  pose proof (proj1 Hmatch) as Hsource.
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource)
    as (Hmachine & Halign & walk & pa & tlb_data & Htranslate & Hwalk & Hdeny).
  set (h_read := set_icache (set_tlb h tlb_data) ic).
  set (code := exception_code ExcLoadAccessFault).
  set (htrap := apply_trap h_read false code (read_xreg h rs1)).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (scalar_exact_board_aligned_lr_protection_trap_from_fetch sys h s (input_step_no i)
    raw aw aq rl rs1 rd tlb ic pa tlb_data txns walk fetched tf
    Hop Hdecode Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hmachine)
    Halign Htranslate Hwalk Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec code))
    as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
  exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hfinal].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
    unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hicache.
Qed.

End Replay.
