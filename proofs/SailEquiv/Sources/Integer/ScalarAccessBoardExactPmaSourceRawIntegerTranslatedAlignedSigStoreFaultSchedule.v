(** Raw integer SW source replay for translated aligned SIG rejection. *)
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
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardControls ScalarAccessBoardMisaProfile
  ScalarAccessBoardDeviceWordPayload.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw txns tlb ic pa walk final_tlb,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    raw = encode_store W4 imm rs src /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccStore in
    is_aligned va W4 = true /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    range_contains sail_sig_base sail_sig_size pa W4 = true /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
    (scalar_sig_native_store_target pa W4 = ScalarSigRejected \/
      (pa = scalar_board_sig_platform_write_pa_focused /\
       scalar_sig_native_store_target pa W4 = ScalarSigPlatform /\
       sail_sig_platform_write (sys_sig sys)
         (zext64 (scalar_store_payload W4 (read_xreg h src))) = None)).

Definition scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & raw & txns & tlb & ic & pa & walk & final_tlb &
    Hfetch & Hbus & Hopcode & Halign & Hactive & Htranslate & Hwalk & Hrange & Hallow & Hroute).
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
  assert (Haddressed : forall entry,
    R_hart postfetch entry -> R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      R_hart (set_tlb postfetch final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 value) (walk ++ [(BusStore pa W4
          (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)])
        (StoreFault ExcStoreAccessFault va [] final_tlb) /\
      bus_txns_step bus (walk ++ [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]) sys sys /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 value)
        (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)))
        (body, mem) tr).
  { intros entry Hentry Hcache Hcontrols Hid.
    destruct Hroute as [Hnative | (Hplatform & Htarget & Hreserved)].
    - assert (Hcfgdev : cfg =
        ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.cfg).
      { unfold cfg, board,
          ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.cfg,
          ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.board.
        reflexivity. }
      rewrite Hcfgdev in Htranslate.
      destruct (scalar_exact_board_translated_aligned_sig_store_device_fault_from_walk
        va pa W4 value postfetch entry final_tlb walk sys Halign Hrange Hactive Htranslate Hwalk Hsingle
        Hallow Hnative Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & _ & tr & _ & Hrelated & Hcache' & Hframe & Hwrite & Hstore & Hroutebus & _).
      exists body, tr. exact (conj Hrelated (conj Hcache' (conj Hframe
        (conj Hstore (conj Hroutebus Hwrite))))).
    - subst pa.
      assert (Hcfgreserved : cfg =
        ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.cfg).
      { unfold cfg, board,
          ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.cfg,
          ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.board.
        reflexivity. }
      rewrite Hcfgreserved in Htranslate.
      destruct (scalar_exact_board_translated_aligned_sig_platform_store_reserved_from_walk
        va value postfetch entry final_tlb walk sys Halign Hactive Htranslate Hwalk Hsingle Hallow
        Hreserved Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & _ & tr & _ & Hrelated & Hcache' & Hframe & Hwrite & Hstore & Hroutebus & _).
      assert (Hpayload : le_bytes_to_word64 (word_to_le_bytes W4 value) =
          zext64 (scalar_store_payload W4 value)).
      { pose proof (scalar_source_device_w4_store_txn_agrees
          scalar_board_sig_platform_write_pa_focused value) as Htxn.
        pose proof (f_equal (fun t => match fst t with
          | BusStore _ _ data => data | _ => Z_to_bv 64 0 end) Htxn) as Hdata.
        exact Hdata. }
      rewrite <- Hcfgreserved in Hstore.
      rewrite <- Hpayload in Hstore, Hroutebus.
      unfold ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreReservedFromWalk.bus
        in Hroutebus.
      unfold postfetch in Hstore, Hwrite.
      cbn in Hstore, Hwrite.
      exists body, tr. exact (conj Hrelated (conj Hcache' (conj Hframe
        (conj Hstore (conj Hroutebus Hwrite))))). }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry -> R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry -> scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true -> R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
        (word_to_le_bytes W4 value) (walk ++ [(BusStore pa W4
          (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)])
        (StoreFault ExcStoreAccessFault va [] final_tlb) /\
      bus_txns_step bus (walk ++ [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]) sys sys /\
      R_hart (set_tlb postfetch final_tlb) body /\ R_scalar_direct_translation_cache final_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, 4)))
        (entry, mem)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)) (ST.Virtaddr va))
        (body, mem) tr).
  { intros entry postfetch0 Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hid)
      as (body & tstore & Hrelated & Hcache' & Hframe & Hstore & Hbusroute & Hwrite).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregs.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W4 rs imm
      Hentry Hstatus Hregs HS Hpmm') as (ti & ta & _ & Hinfo & Haddr & _).
    destruct (sail_rX_bits_runs reject_effects entry src) as (tr & Hread0).
    rewrite <- (R_hart_xregs postfetch entry Hentry src) in Hread0.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread0) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T e [regs physical]; reflexivity) imm (ST.Regidx rs) (ST.Regidx src) W4 value ai
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body) ctx (sail_pc body)
      (entry, mem) (entry, mem) (entry, mem) (body, mem) tr ti ta tstore Hread Hinfo Haddr Hwrite)
      as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    exists body, (tr ++ ti ++ ta ++ tstore). exact (conj Hstore (conj Hbusroute
      (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_raw_integer_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw W4 ExcStoreAccessFault va (sys_ram sys)
    (fun xs => xs = walk ++ [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)])
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch1 Hentry Hcache Hcontrols Hpmm' HS Hclint Hid;
      destruct (Hcallback entry Hentry Hcache Hcontrols Hpmm' HS Hclint Hid)
        as (body & tr & Hproof);
      exists body, final_tlb, (ST.E_SAMO_Access_Fault tt),
        (walk ++ [(BusStore pa W4 (le_bytes_to_word64 (word_to_le_bytes W4 value)), BusFault)]), tr;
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

Theorem scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_integer_translated_aligned_sig_store_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
