(** * Clocked board trap for an aligned translated RAM STORE denied by PMP *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks MemComposition StoreBuffer IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessAlignedLoadFrameMacro
  ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessExecuteStore ScalarAccessActiveStore
  ScalarAccessStoreTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessAlignedStorePmpRun ScalarAccessAlignedPmpDenial
  ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation ScalarAccessFaultAddress.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_aligned_ram_store_pmp_trap_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic pa tlb_data fetch_bus walk :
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
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_board_fetch_replay sys h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  pmp_check (csr_pmp cs) eff pa w AccStore = false ->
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
    R_hart htrap final /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_wfi_boundary htrap final /\
    R_sail_reservation (hart_reservation htrap) final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read h_data htrap sys_final
    [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hdeny Hrange Hepc Hsd Hmachine Hvec.
  pose proof (scalar_boundary_hart_related _ _ _ Hboundary) as Hrel.
  pose proof (scalar_boundary_devices_related _ _ _ Hboundary) as Hdev.
  pose proof (scalar_boundary_software_mip _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_boundary_controls _ _ _ Hboundary) as Hcontrols.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sample).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact (scalar_boundary_direct_cache _ _ _ Hboundary)].
    unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  destruct Hreplay as (Hfetch_ok & _ & Hfetch).
  destruct (Hfetch sample Hsample Hsample_cache (scalar_board_sv39_controls_frame s sample
    (scalar_board_controls_through_irq_sample s) Hcontrols))
    as (Hsource_fetch & Hfetch_bus & fetched & t_fetch & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).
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
  destruct (scalar_board_sv39_controls_frame s body Hbody_frame Hcontrols)
    as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read body rom ram AccStore
    va walk pa tlb_data Hbody Hbody_cache Hbody_paging Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_sail_board_ram_pte_reads_paired 0x80000000 0 cs va body ram Hsize
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_pma Hbody_htif) Hsource_data Hwalk)
    as (translated & t_data & Hdata_run & Htranslated & Hdata_cache & Htranslate_frame).
  change (R_hart h_data translated) in Htranslated.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccStore
    va walk pa tlb_data w Hsource_data Halign) as Hpa.
  pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame
    Htranslate_frame) as Htranslated_frame.
  destruct (scalar_board_sv39_controls_frame s translated Htranslated_frame Hcontrols)
    as [Htranslated_pma _ _ _ _].
  assert (Hbytes : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa
    (width_bytes w) = true) by exact Hrange.
  destruct (scalar_board_ram_data_permissions 0x80000000 translated pa w true Hsize Hbytes Htranslated_pma)
    as (_ & Hrun_pma & _).
  destruct (sail_aligned_store_pmp_denied_from_board board rom ram cs translated eff pa w
    Hpa Hrun_pma (R_hart_pmp _ _ Htranslated) Hlegal Hdeny) as [tphysical Hphysical].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context false false va (Sail.zeros' 5)).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tpage & Hinfo & Haddress & Hpage).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart h_data translated eff Htranslated Hpaging Hsatp))
    as [tpost Hpost].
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
      subst pa. now apply (sail_bare_aligned_store_fault_address board translated mem ai va tpost). }
  destruct Hfault_address as [taddr Hfault_addr].
  destruct (sail_vmem_write_aligned_store_pmp_denied board body translated rom ram va pa w
    (scalar_store_payload w (read_xreg h_read rs2)) ai
    (translation_active cs eff) tpage t_data tphysical taddr
    Halign ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity) Hpage Hdata_run Hphysical Hfault_addr) as [twrite Hvirtual].
  pose proof (scalar_aligned_store_pmp_denied_source translate_addr_direct cfg cs priv []
    tlb tlb_data va pa w (word_to_le_bytes w (read_xreg h rs2)) walk Halign Hsource_data Hdeny) as Hstore.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h_read sample mem fetched mem body translated mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg translated) ctx (sail_pc translated) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  assert (Hempty : hart_sbuf h = []) by exact (scalar_boundary_sbuf_empty _ _ _ Hboundary).
  assert (Hh_data_empty : set_sbuf h_data [] = h_data).
  { unfold h_data, set_sbuf, set_icache, set_tlb. destruct h. cbn in Hempty. subst. reflexivity. }
  assert (Hhtrap_sbuf : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hempty. }
  assert (Hhtrap_empty : set_sbuf htrap [] = htrap).
  { unfold set_sbuf. destruct htrap. cbn in Hhtrap_sbuf. subst. reflexivity. }
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf htrap)) ram ram).
  { rewrite Hhtrap_sbuf. constructor. }
  assert (Hstore' : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w (word_to_le_bytes w (read_xreg h rs2)) walk
    (StoreFault ExcStoreAccessFault va [] tlb_data)).
  { rewrite Hempty. exact Hstore. }
  assert (Hdrain_nil : bus_txns_step bus (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_data []) false code va))) ram ram).
  { rewrite Hh_data_empty. exact Hdrain. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 raw tlb ic tlb_data fetch_bus walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hstore' Hbus Hdrain_nil) as Hsource_raw.
  change (set_icache (set_tlb h tlb_data) ic) with h_data in Hsource_raw.
  rewrite Hh_data_empty in Hsource_raw.
  change (apply_trap h_data false (exception_code exc) va) with htrap in Hsource_raw.
  rewrite Hhtrap_empty, Hhtrap_sbuf, app_nil_r in Hsource_raw.
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_direct_success_translation_load_store_trace cfg cs tlb priv AccStore va walk pa tlb_data Hsource_data). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_boundary_single_hart _ _ _ Hboundary) (scalar_boundary_hart0 _ _ _ Hboundary)
      Hrequests Hsource_raw). }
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
  pose proof (scalar_board_clock_filters_preserved s translated Htranslated_frame Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear translated
    (if delegated then ST.Supervisor else ST.Machine) Hzero_body)) as Hclock.
  destruct (scalar_sail_board_ordinary_trap_finalize_from_active board sys h h_data s s_irq translated
    step_no exc (ST.E_SAMO_Access_Fault tt) va _ t_irq tbody
    Hkind Htranslated Hwait Hbody_devices Hbody_mip Hdata_cache Htranslated_frame Hbody_res HS_translated
    Hepc Hsd Hmachine Hvec Hclock Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hrelated & Hround & Hsaved & Hres).
  exists final, trace. split; [exact Hsource_raw|]. split; [exact Hsail|].
  split; [exact Hretired|]. split; [exact Hrelated|].
  split; [exact Hround|]. split; [exact Hsaved|]. now split.
Qed.
