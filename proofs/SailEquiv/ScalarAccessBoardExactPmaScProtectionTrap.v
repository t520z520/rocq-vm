(** * Exact-PMA board replay of aligned SC protection rejection *)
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
  ScalarAccessBoardExactPmaScProtectionFault ScalarAccessBoardScWrite
  ScalarAccessScSetup ScalarAccessBoardScVmemWrite ScalarAccessExecuteStore ScalarAccessAtomicExecuteFault
  ScalarAccessPmaRangeComposition
  ScalarAccessAlignedStorePmpRun ScalarAccessBoardAtomicGeometry XRegBridge SailPostlude
  ScalarAccessAtomicSourceTranslation
  ScalarAccessLrScRawDecode
  ScalarAccessVirtualRead Sv39EquivAtomicPermission ScalarAccessFetchDataFrame
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ICacheBoundary MacroSchedule SeqMacro StoreBuffer IrqEquivActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** Once translation has selected the physical address, both reservation
    outcomes deliver the same virtual-address memory exception. *)
Theorem sail_exact_board_sc_translate_and_write_protection_denied ram_size cs s translated rom ram
    va pa aw priv aq rl ai rsrv ttranslation taddress ttrap target outcome
    (data : mword (8 * width_bytes_Z (atomic_width_to_access aw))) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv priv ->
  R_sail_reservation rsrv translated ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) priv pa w AccStore = false \/
    pma_check_access cfg pa w AccStore true false = None) ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  sail_run handle (Sail.exception_vaddr ai va (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) target (translated, mem) taddress ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap ->
  exists trace,
    sail_run handle (Sail.translate_and_write_value va width data kind ai (aq && rl) rl true)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hai Hres Halign_pa Hpmp Hlegal Htable Hdenied Htranslate Haddress Htrap.
  destruct (sail_exact_board_sc_phys_protection_denied ram_size cs translated rom ram pa aw priv aq rl
    Hsize Halign_pa Hpmp Hlegal Htable Hdenied) as (tmiss & tmatch_policy & Hmiss & Hmatch).
  destruct (scalar_sail_board_sc_match_reservation board translated mem rsrv pa eq_refl Hres)
    as [tmatch Hreservation].
  pose proof (ScalarAccessBoardScWrite.sail_sc_reservation_gate handle (ST.Physaddr pa)
    (translated, mem) (reservation_matches cfg rsrv pa) tmatch Hreservation) as Hgate.
  destruct (reservation_matches cfg rsrv pa).
  all: eexists; unfold Sail.translate_and_write_value.
  all: eapply sail_run_bind; [exact Htranslate|].
  all: cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hgate|].
  all: cbn beta iota zeta.
  - eapply sail_run_bind; [rewrite Hai; exact Hmatch|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
  - eapply sail_run_bind; [rewrite Hai; exact Hmiss|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
Qed.

(** Both reservation branches return the aligned SC access fault in the
    translated state, before destination writeback or reservation cancellation. *)
Theorem sail_exact_board_sc_execute_protection_denied ram_size h s translated rom ram
    aw aq rl rs1 rs2 rd pa ttranslation :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let access := ST.StoreConditional (aq, rl, ST.Data) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  scalar_paging_registers cs eff s ->
  scalar_paging_registers cs eff translated ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  (translation_active cs eff = false -> pa = va) ->
  is_aligned pa w = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
    pma_check_access cfg pa w AccStore true false = None) ->
  R_sail_reservation (hart_reservation h) translated ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  exists trace, sail_run handle
    (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
    (s, mem) result (translated, mem) trace.
Proof.
  intros board cfg handle mem cs priv eff va w access ctx result Hsize Hrel Hpaging Hpaged_trans
    Hstatus HS Hpmm Halign Hbare Halign_pa Hpmp Hlegal Htable Hdeny Hres Htranslate.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board s mem eff aq rl HS Hpmm)
    as (tpmlen & Hpmlen).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hphysical_mode.
  destruct (sail_scalar_sc_setup board h s mem cs priv aq rl rs1 (Z_to_bv 12 0) w
    0 tpmlen _ tmode (R_hart_xregs _ _ Hrel) Hstatus_reg Hcur Hmpv Hmpp
    Hpmlen eq_refl Hphysical_mode) as (ti & ta & Hinfo & Haddr).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0))))) (s, mem) ta)
    in Haddr.
  rewrite Hzero in Haddr.
  assert (Hread_priv : exists tp,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (s, mem)
      (ST.register_lookup sail_priv_reg s) (s, mem) tp).
  { eexists. eapply SailRunNext with (s1 := (s, mem)); [reflexivity | constructor]. }
  destruct Hread_priv as (tp & Hpriv).
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
    (translated, mem) result (translated, mem) ttrap).
  { assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context false false va ai ltac:(destruct eff; reflexivity)). }
    unfold Sail.memory_exception, Sail.trap, result, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpaging) as (tpaging & Hactive).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hpaged_trans)
    as (tpolicy_page & Htranslated_active).
  assert (Hfault_addr : exists taddr, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hvmem.
    - exists tpolicy_page.
      assert (Hfault_at_base : scalar_fault_address va pa pa = va).
      { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
      pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tpolicy_page Htranslated_active) as Haddress.
      now rewrite Hfault_at_base in Haddress.
    - rewrite (Hbare eq_refl).
      exact (sail_bare_aligned_store_fault_address board translated mem ai va
        tpolicy_page Htranslated_active). }
  destruct Hfault_addr as (taddr & Hfault_addr).
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned Hsplit].
  destruct (sail_exact_board_sc_translate_and_write_protection_denied ram_size cs s translated rom ram
    (ST.Virtaddr va) pa aw eff aq rl ai (hart_reservation h) ttranslation taddr ttrap va result
    (scalar_store_payload w (read_xreg h rs2))
    Hsize eq_refl Hres Halign_pa Hpmp Hlegal Htable Hdeny Htranslate Hfault_addr Htrap)
    as (twrite & Hwrite).
  destruct (sail_vmem_write_addr_aligned_sc handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai aq rl (scalar_store_payload w (read_xreg h rs2))
    (s, mem) (translated, mem) (ST.register_lookup sail_priv_reg s) (translation_active cs eff)
    (width_bytes_Z w) 0 tp tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Haligned Hsplit Hactive Hwrite) as (tm & Hvirtual & _).
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tx Hread_src].
  pose proof (R_hart_xregs h s Hrel rs2) as Hsrc.
  rewrite <- Hsrc in Hread_src.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread_src) as Hread.
  destruct (sail_execute_sc_from_address_fault handle ltac:(intros T e [regs memory]; reflexivity)
    aw aq rl rs1 rs2 rd (ST.Virtaddr va) ai (read_xreg h rs2)
    (s, mem) (s, mem) (translated, mem) result tx ti ta tm Hread Hinfo Haddr Hvirtual)
    as [trace Hexecute].
  assert (Hoffset : Sail.with_excinst_offset result (ST.Virtaddr va) = result).
  { exact (scalar_address_trap_offset_at_base (ST.E_SAMO_Access_Fault tt) va
      (ST.register_lookup sail_priv_reg translated) (sail_pc translated)). }
  rewrite Hoffset in Hexecute.
  exists trace. exact Hexecute.
Qed.

Theorem scalar_exact_board_aligned_sc_protection_trap_from_fetch `{FloatOps}
    sys h s step_no raw aw aq rl (rs1 rs2 rd : reg_id) tlb ic pa tlb_data fetch_bus walk fetched t_fetch :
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
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) ->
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
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
    pma_check_access cfg pa w AccStore true false = None) ->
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
    Hop Hdecode_sc Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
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
  rewrite Hdecode_sc in Hsource_fetch.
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
  destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_read body rom ram AccStore
    (ST.StoreConditional (aq, rl, ST.Data)) va walk pa tlb_data Hbody Hbody_cache Hbody_paging (Sv39AtomicPermSC aq rl)
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsource_data Hwalk)
    as (translated & t_data & Hdata_run & _ & Htranslated & Hdata_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore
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
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) translated).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg translated = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
      Hfetch_frame Htranslate_frame) by (reflexivity || discriminate).
    exact Hreservation. }
  destruct (sail_exact_board_sc_execute_protection_denied 0x80000000 h_read body translated rom ram
    aw aq rl rs1 rs2 rd pa t_data Hsize Hbody Hbody_paging
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp)
    Hstatus HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm)
    Halign Hbare Hpa (R_hart_pmp _ _ Htranslated) Hlegal Htranslated_pma Hdeny Hbody_res Hdata_run)
    as (texec & Hexec).
  set (insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)).
  set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va).
  assert (Hdecode : sail_run handle (Sail.ext_decode raw) (fetched, mem) insn (fetched, mem) []).
  { unfold insn, w. rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode_sc). constructor. }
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
        (I_SC aw aq rl rd rs1 rs2) aw rs1 AccStore true exc tlb_data Hwait Hnone Hsource_fetch Hbuffer _ Halign _).
      + right. left. now repeat eexists.
      + right. exists pa. split; [exact Hsource_data|]. split; [exact Hdeny|reflexivity].
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccStore va walk pa tlb_data Hsource_data). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { exact (scalar_successful_ram_transactions_routable board (fetch_bus ++ walk) ram ram
      (proj2 (@Forall_app BusTxn scalar_ram_load_store_success fetch_bus walk)
        (conj Hfetch_ok Hwalk_ok)) Hbus). }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hkind : scalar_address_exception exc (ST.E_SAMO_Access_Fault tt)) by constructor.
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
    step_no exc (ST.E_SAMO_Access_Fault tt) va _ t_irq tbody Hboundary Htranslated_mhartid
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

Definition scalar_exact_board_sc_protection_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 rs2 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      exists walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
          pma_check_access cfg pa w AccStore true false = None)).

Theorem scalar_exact_board_sc_protection_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_protection_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & rs2 & fetched & tf &
      Hop & Hdecode & Hactual & Hpolicy).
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
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch))
    as (Hmachine & Halign & walk & pa & tlb_data & Htranslate & Hwalk & Hdeny).
  set (va := read_xreg h rs1).
  set (code := exception_code ExcStoreAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (scalar_exact_board_aligned_sc_protection_trap_from_fetch sys h s (input_step_no i)
    raw aw aq rl rs1 rs2 rd tlb ic pa tlb_data txns walk fetched tf Hop Hdecode
    Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm _ Hmachine) Halign Htranslate Hwalk Hdeny Hepc Hsd (fun _ => Hnonguest) (Hvec code))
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
