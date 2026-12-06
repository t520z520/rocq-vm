(** * Aligned base STORE traps from a matched fetch and a direct translation failure *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition StoreBuffer IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessSv39PageFault ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedLoadFrameMacro ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessExecuteStore ScalarAccessActiveStore
  ScalarAccessRoutedTrapMacro ScalarAccessStoreTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessStoreRawDecode.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_aligned_store_translation_fault_access h s rom ram w (imm : bv 12) rs1 rs2 walk (page : bool) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let source := read_xreg h rs2 in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let exc := if page then ExcStorePageFault else ExcStoreAccessFault in
  let ctx := scalar_fault_context false page va (Sail.zeros' 5) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_board_sv39_controls s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists ti ta tr,
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) (hart_tlb h)
      va w (word_to_le_bytes w source) walk (StoreFault exc va (hart_sbuf h) (hart_tlb h)) /\
    sail_run handle (Sail.default_access_info (ST.Store ST.Data)) (s, mem) ai (s, mem) ti /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm)
      (ST.Store ST.Data) ai (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) ta /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false) (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s))) (s, mem) tr.
Proof.
  intros board cfg handle mem bus cs priv eff va source ai exc ctx Hhart Hcache Hcontrols Hpaging
    Hsatp Hstatus Hlegal HS Hpmm Halign Hsource Hbus.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_sail_board_source_translation_fault 0x80000000 0 h s rom ram AccStore va walk exc
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore
    (scalar_full_sail_board_pte_pma_denial_reflects 0) Hsource Hbus)
    as (t_walk & context & fault & Hwalking & _ & Hbits & Hva & _ & Hfault & observed & Hshape).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault context va Hwalk_bits Hva)
    as [Htag Hcause].
  assert (Htags : scalar_fault_type false (scalar_sv39_is_page_fault fault) = scalar_fault_type false page).
  { unfold exc in Hfault. destruct fault, page; cbn in Hfault |- *;
      first [reflexivity|discriminate Hfault]. }
  assert (Hctx : context = ctx).
  { rewrite Hshape in Htag. change (observed = scalar_fault_type false (scalar_sv39_is_page_fault fault)) in Htag.
    rewrite Hshape, Htag, Htags. destruct page; reflexivity. }
  change (sail_exception_outcome context = HTrap false (exception_code (sv39_walk_exception AccStore fault)) va)
    in Hcause. rewrite Hfault in Hcause.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs1 imm Hhart Hstatus
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) HS Hpmm)
    as (ti & ta & tp & Hinfo & Haddress & Hactive).
  destruct (scalar_virtual_store_translation_fault_agrees board cfg translate_addr_direct cs priv
    (hart_sbuf h) (hart_tlb h) s mem s mem va w (scalar_store_payload w source) ai
    (word_to_le_bytes w source) walk exc context tp t_walk
    (or_introl Halign) (scalar_virtual_ranges_aligned va w (translation_active cs eff) Halign)
    Hsource Hcause Hactive Hwalking) as (tr & Hstore & _ & Hvirtual).
  exists ti, ta, tr. rewrite Hctx in Hvirtual. exact (conj Hstore (conj Hinfo (conj Haddress Hvirtual))).
Qed.

Local Lemma scalar_pte_walk_fault_kind cfg cs eff acc va lvl ppn walk leaf err :
  sv39_ptw cfg cs eff acc va lvl ppn walk leaf err ->
  forall exc, err = Some exc ->
    exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  induction 1; intros exc Heq; try discriminate;
    first [solve [inversion Heq; subst; auto] | now apply IHsv39_ptw].
Qed.

Lemma scalar_store_direct_translation_fault_kind cfg cs tlb priv acc va walk exc :
  translate_addr_direct cfg cs tlb priv acc va walk (TransFault exc) ->
  exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  inversion 1; subst; try solve [now left].
  eapply scalar_pte_walk_fault_kind; [eassumption|reflexivity].
Qed.

Theorem scalar_sail_board_aligned_store_translation_trap_full_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic fetch_bus walk (page : bool) :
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
  let exc := if page then ExcStorePageFault else ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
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
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read htrap sys_final
    [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hepc Hsd Hmachine Hvec.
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
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame_controls.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.misa) Hfetch_frame
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context false page va (Sail.zeros' 5)).
  assert (Hempty : hart_sbuf h = []) by exact (scalar_boundary_sbuf_empty _ _ _ Hboundary).
  assert (Hh_read_empty : set_sbuf h_read [] = h_read).
  { unfold h_read, set_sbuf, set_icache, set_tlb. destruct h. cbn in Hempty. subst. reflexivity. }
  destruct (scalar_aligned_store_translation_fault_access h_read body rom ram w imm rs1 rs2 walk page
    Hbody Hbody_cache (scalar_board_sv39_controls_frame s body Hbody_frame_controls Hcontrols)
    Hpaging Hsatp Hstatus Hlegal HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame_controls Hpmm)
    Halign Hsource_data Hwalk) as (ti & ta & twrite & Hstore & Hinfo & Haddress & Hvirtual).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h_read sample mem fetched mem body body mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (scalar_fault_type false page) va, sail_pc body)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context (scalar_fault_type false page) va, sail_pc body)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  assert (Hhtrap_sbuf : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hempty. }
  assert (Hhtrap_empty : set_sbuf htrap [] = htrap).
  { unfold set_sbuf. destruct htrap. cbn in Hhtrap_sbuf. subst. reflexivity. }
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf htrap)) ram ram).
  { rewrite Hhtrap_sbuf. constructor. }
  assert (Hstore' : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault exc va [] tlb)).
  { change (hart_sbuf h_read) with (hart_sbuf h) in Hstore. rewrite Hempty in Hstore.
    rewrite Hempty. exact Hstore. }
  assert (Hdrain_nil : bus_txns_step bus (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read []) false code va))) ram ram).
  { rewrite Hh_read_empty. exact Hdrain. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 raw tlb ic tlb fetch_bus walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hstore' Hbus Hdrain_nil) as Hsource.
  change (set_icache (set_tlb h tlb) ic) with h_read in Hsource.
  rewrite Hh_read_empty in Hsource.
  change (apply_trap h_read false (exception_code exc) va) with htrap in Hsource.
  rewrite Hhtrap_empty, Hhtrap_sbuf, app_nil_r in Hsource.
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv AccStore va walk exc ram
      ltac:(lia) Hsource_data Hwalk). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_boundary_single_hart _ _ _ Hboundary) (scalar_boundary_hart0 _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hkind : scalar_address_exception exc (scalar_fault_type false page)).
  { unfold exc. destruct page; constructor. }
  assert (Hbody_devices : R_sail_board_devices sys body).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched body Hfetch_frame
      ltac:(intros; reflexivity) Hdev). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg body = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched body sail_reservation_addr_reg
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hreservation. }
  pose proof (scalar_board_clock_filters_preserved s body Hbody_frame_controls Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body
    (if delegated then ST.Supervisor else ST.Machine) Hzero_body)) as Hclock.
  destruct (scalar_sail_board_ordinary_trap_finalize_from_active board sys h h_read s s_irq body
    step_no exc (scalar_fault_type false page) va _ t_irq tbody
    Hkind Hbody Hwait Hbody_devices Hbody_mip Hbody_cache Hbody_frame_controls Hbody_res HS_body
    Hepc Hsd Hmachine Hvec Hclock Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hrelated & Hround & Hsaved & Hres).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hretired|]. split; [exact Hrelated|].
  split; [exact Hround|]. split; [exact Hsaved|]. now split.
Qed.

Theorem scalar_sail_board_dispatch_raw_aligned_store_translation_trap `{FloatOps}
    sys h s step_no raw w rs1 rs2 delta tlb ic fetch_bus walk exc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let va := bv_add (read_xreg h rs1) delta in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  scalar_board_fetch_replay sys h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime cs priv eff ram bus va code delegated vec
    Hprofile Hwait Hnone Hop Hdecode Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Htranslate Hwalk Hepc Hsd Hmachine Hvec.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hop Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  assert (Hcause : exists page : bool, exc = if page then ExcStorePageFault else ExcStoreAccessFault).
  { destruct (scalar_store_direct_translation_fault_kind cfg cs tlb priv AccStore va walk exc Htranslate)
      as [Hpage|Haccess].
    - exists true. exact Hpage.
    - exists false. exact Haccess. }
  destruct Hcause as [page ->].
  destruct (scalar_sail_board_aligned_store_translation_trap_full_from_fetch sys h s step_no
    w imm rs1 rs2 tlb ic fetch_bus walk page Hprofile Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hepc Hsd Hmachine Hvec)
    as (s' & trace & _ & _ & _ & _ & Hround & Hsaved & Hreservation & _).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
