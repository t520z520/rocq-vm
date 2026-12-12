(** Raw integer source replay for native rejection of a Bare aligned SIG store. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv FenceEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary SeqMacroOutcome BoundaryOutcomeAgreement
  ClintEquiv_Profile PmpEquiv PCBridge XRegBridge MemComposition ScalarAccessDirectTranslationCache
  ScalarAccessExecuteStore ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessPointerMask ScalarAccessSetupPmm ScalarAccessSourceBoardMacro
  ScalarAccessPmaRangeComposition ScalarPagingProfilePreservation
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaRawIntegerRoutedWrittenRamFault
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardControls ScalarAccessBoardMisaProfile
  ScalarAccessBoardDeviceWordPayload ScalarAccessBoardExactPmaBareDeviceStoreWidth.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessSetupPmm ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessVirtualEntry
  ScalarAccessBoardExactPmaSigStoreDecode ScalarAccessBoardExactPmaCheckedMmioStoreFaultAt
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultMmio
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultSource
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessFaultAddress ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintTranslatedSplitStoreDeviceVirtual
  ScalarAccessAlignedSource ScalarAccessVirtualWrite ScalarAccessFpStoreExecution
  ScalarAccessPmaRangeComposition ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPma ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ClockBridge PCBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpBareSigStoreExecuteWrapper.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardMisaProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryTrapHandler.


From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSigPlatformStoreRejected
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_bare_aligned_sig_store_rejected sys va w value : Prop :=
  scalar_sig_native_store_target va w = ScalarSigRejected \/
  (w = W4 /\ va = scalar_board_sig_platform_write_pa_focused /\
    sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = None).

Local Lemma bare_aligned_sig_store_fault_mmio sys entry va w value :
  range_contains sail_sig_base sail_sig_size va w = true ->
  scalar_exact_board_bare_aligned_sig_store_rejected sys va w value ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  (exists tr,
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr va) (width_bytes_Z w))
      (entry, board_memory sys) true (entry, board_memory sys) tr) /\
  (exists tr,
    sail_run handle (Sail.mmio_write (ST.Physaddr va) (width_bytes_Z w) (scalar_store_payload w value))
      (entry, board_memory sys) (Values.Err (ST.Physaddr va, ST.E_SAMO_Access_Fault tt))
      (entry, board_memory sys) tr).
Proof.
  intros Hrange [Hnative | [-> [-> Hreserved]]] Hid.
  - destruct (scalar_exact_board_translated_aligned_sig_store_rejected_mmio va w
      (scalar_store_payload w value) sys entry Hrange Hnative Hid)
      as (tr_mmio & tr_write & Hmmio & Hwrite).
    split; [now exists tr_mmio|now exists tr_write].
  - split.
    + eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
      change (Sail.get_config_rvfi tt) with false.
      eapply sail_run_bind with (v := false).
      * unfold Sail.within_clint.
        change (ST.not Sail.plat_have_clint) with false.
        eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid. constructor.
      * cbn beta iota zeta.
        change (Sail.within_sig (ST.Physaddr scalar_board_sig_platform_write_pa_focused) 4)
          with (ST.returnM true).
        eapply sail_run_bind with (v := true); constructor.
    + destruct (scalar_sig_platform_rejected_word_runs (scalar_store_payload W4 value)
        (sys_sig sys) entry Hreserved) as (tr & Hwrite).
      exists tr.
      exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board (board_memory sys) _ _ _ _ _ _ Hwrite).
Qed.

Local Lemma scalar_exact_board_bare_aligned_sig_native_store_write_addr
    h sys w (value : word64) entry va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  is_aligned va w = true ->
  range_contains sail_sig_base sail_sig_size va w = true ->
  scalar_exact_board_bare_aligned_sig_store_rejected sys va w value ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff va w AccStore = true ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  exists tr,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w value)
        (ST.Store ST.Data)
        {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
           ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
        false false false)
      (entry, board_memory sys)
      (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg entry,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc entry)))
      (entry, board_memory sys) tr.
Proof.
  intros cs priv eff Halign Hrange Hreject Hbare Hallow Hpaging Hsatp
    Hlegal Hentry Hcache Hhartid Hcontrols.
  set (mem := board_memory sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hregisters)
    as (tpage & Hpage).
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Store ST.Data)
    entry mem Hregisters Hbare eq_refl) as (ttrans & Htranslate).
  assert (Hpa_pma : pma_check_range cfg va (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs).
  { pose proof (scalar_exact_board_sig_store_aperture_pma va w Hrange) as Hpma.
    unfold pma_check_access in Hpma. exact Hpma. }
  destruct (bare_aligned_sig_store_fault_mmio sys entry va w value Hrange Hreject Hhartid)
    as (Hmmio & Hread).
  destruct (scalar_exact_board_checked_mmio_store_fault_at va w value cs priv sys entry
    Hpa_pma (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign)
    Hmmio
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (R_hart_pmp _ _ Hentry) Hlegal Hallow
    Hread)
    as (tea & twrite & Hea & Hwrite).
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
      (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (Values.Ok (ST.Physaddr va, ST.PBMT_PMA, tt)) (entry, mem) ttrans)
    in Htranslate.
  destruct (sail_bare_load_fragment_fault_address board entry mem ai va va tpage Hpage)
    as (texception & Haddress).
  assert (Hranges : scalar_virtual_ranges false va w = [(va, width_bytes w)]).
  { destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & Hsplit & Hplan).
    rewrite Hplan. destruct (false && (second >? 0))%bool; cbn; reflexivity. }
  destruct (@sail_vmem_write_addr_single_fragment_value_fault board entry entry entry
    mem mem va va va va w value ai false tpage ttrans tea twrite texception
    Hranges ltac:(unfold Sail.access_is_gva, ai; destruct eff; reflexivity)
    Hpage Htranslate Hea Hwrite Haddress) as (trace & Hrun).
  exists trace. exact Hrun.
Qed.

Definition scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw txns tlb ic w,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store w imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va w = true /\
    translation_active cs eff = false /\
    range_contains sail_sig_base sail_sig_size va w = true /\
    pmp_check (csr_pmp cs) eff va w AccStore = true /\
    scalar_exact_board_bare_aligned_sig_store_rejected sys va w (read_xreg h src).

Definition scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & raw & txns & tlb & ic & w &
    Hfetch & Hbus & Hopcode & Halign & Hbare & Hrange & Hallow & Hroute).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s txns raw tlb ic
    (sys_ram sys) Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (value := read_xreg h src).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (mem := board_memory sys).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  assert (Hsame : scalar_source_board_ram sys (sys_ram sys) = sys) by (destruct sys; reflexivity).
  set (data_route := [(BusStore va w (le_bytes_to_word64 (word_to_le_bytes w value)), BusFault)]).
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccStore va [] (TransOk va tlb)).
  { exact (TransDirect_Bare cfg cs tlb priv AccStore va Hbare). }
  assert (Hphysical :
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
      (word_to_le_bytes w value) data_route (StoreFault ExcStoreAccessFault va [] tlb) /\
    bus_txns_step bus data_route sys sys).
  { assert (Hallow' : pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) va w AccStore = true)
      by exact Hallow.
    destruct Hroute as [Hnative | [-> [Hpa Hreserved]]].
    - pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_source
        va va w value cs priv tlb tlb [] sys Halign Hrange Htranslate
        ltac:(constructor) Hsingle Hnative) as Hphysical.
      rewrite Hallow' in Hphysical.
      exact (conj (proj1 Hphysical) (proj1 (proj2 Hphysical))).
    - assert (Hplatform : translate_addr_direct cfg cs tlb priv AccStore va []
        (TransOk scalar_board_sig_platform_write_pa_focused tlb)).
      { rewrite <- Hpa. exact Htranslate. }
      rewrite Hpa in Hallow'.
      pose proof (scalar_exact_board_translated_aligned_sig_platform_store_source va value cs priv
        tlb tlb [] sys Halign Hplatform ltac:(constructor) Hsingle Hallow') as Hphysical.
      cbv zeta in Hphysical. fold value in Hreserved. rewrite Hreserved in Hphysical.
      pose proof (scalar_source_device_w4_store_txn_agrees va value) as Htxn.
      unfold scalar_source_device_store_txn in Htxn.
      pose proof (f_equal (fun t => match fst t with
        | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
      change (le_bytes_to_word64 (word_to_le_bytes W4 value) =
        zext64 (scalar_store_payload W4 value)) in Hdata.
      pose proof (conj (proj1 Hphysical) (proj1 (proj2 Hphysical))) as Hboth.
      set (platform_route := [(BusStore scalar_board_sig_platform_write_pa_focused W4
        (zext64 (scalar_store_payload W4 value)), BusFault)]) in *.
      change (store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 value) platform_route (StoreFault ExcStoreAccessFault va [] tlb) /\
        bus_txns_step bus platform_route sys sys) in Hboth.
      unfold platform_route in Hboth. rewrite <- Hpa in Hboth.
      unfold data_route. rewrite Hdata. exact Hboth. }
  destruct Hphysical as (Hstore & Hroutebus).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry -> R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry -> scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true -> R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) (data_route)
        (StoreFault ExcStoreAccessFault va [] tlb) /\
      bus_txns_step bus (data_route) sys sys /\
      R_hart (set_tlb postfetch tlb) body /\ R_scalar_direct_translation_cache tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z w)))
        (entry, mem)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)) (ST.Virtaddr va))
        (body, mem) tr).
  { intros entry postfetch0 Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hid.
    destruct (scalar_exact_board_bare_aligned_sig_native_store_write_addr
      postfetch sys w value entry va Halign Hrange Hroute Hbare Hallow Hpaging Hsatp Hpmp
      Hentry Hcache Hid Hentrycontrols) as (tstore & Hwrite).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregs.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true w rs imm
      Hentry Hstatus Hregs HS Hpmm') as (ti & ta & _ & Hinfo & Haddr & _).
    destruct (sail_rX_bits_runs reject_effects entry src) as (tr & Hread0).
    rewrite <- (R_hart_xregs postfetch entry Hentry src) in Hread0.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread0) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T e [regs physical]; reflexivity) imm (ST.Regidx rs) (ST.Regidx src) w value ai
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg entry) ctx (sail_pc entry)
      (entry, mem) (entry, mem) (entry, mem) (entry, mem) tr ti ta tstore Hread Hinfo Haddr Hwrite)
      as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    exists entry, (tr ++ ti ++ ta ++ tstore). exact (conj Hstore (conj Hroutebus
      (conj Hentry (conj Hcache (conj (fun _ _ => eq_refl) Hexec))))). }
  destruct (@scalar_exact_board_raw_integer_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw w ExcStoreAccessFault va (sys_ram sys)
    (fun xs => xs = data_route)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch1 Hentry Hcache Hcontrols Hpmm' HS Hclint Hid;
      destruct (Hcallback entry Hentry Hcache Hcontrols Hpmm' HS Hclint Hid)
        as (body & tr & Hproof);
      exists body, tlb, (ST.E_SAMO_Access_Fault tt),
        (data_route), tr;
      split; [reflexivity|]; split; [exact ScalarAccessStore|];
      fold value in Hproof; rewrite Hsame; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va) (txns ++ data)).
  exists sys_final, trapped, obs. split; [exact Hmem|]. split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _]. eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)). rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split. * right. exists sys. now rewrite Hsame in Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_bare_aligned_sig_native_store_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
