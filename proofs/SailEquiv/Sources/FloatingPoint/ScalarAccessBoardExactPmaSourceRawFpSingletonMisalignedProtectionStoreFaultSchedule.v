(** * Source replay for base singleton misaligned FP store protection faults *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessStoreMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaStoreFragmentDenial
  ScalarAccessBoardExactPmaMisalignedRamStorePmpDenial
  ScalarAccessSourceTranslation ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceGeometry Sv39EquivWalkBody.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv PCBridge
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaRawFpRoutedWrittenRamFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessPaging ScalarAccessBoardExactPma ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaFpBareAlignedStoreProtection
  ScalarAccessBoardExactPmaTranslatedAlignedStoreProtectionDeniedFromWalk.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFpMisalignedStoreFirstPhysicalFault
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.

Definition scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
        bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
        let rs := bv_extract 15 5 raw in
        let src := bv_extract 20 5 raw in
        let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width fmt in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
        exists pa walk tlb_data,
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
          bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
          (pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
            (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true /\
             exists fault, scalar_first_denied
               (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = Some fault)).


Definition scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_case sys h ->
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
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfs & raw & txns & tlb & ic & fmt &
    Hfetch & Hbus & Hopcode & Hwidth & Halign & Hplan & pa & walk & tlb_data & Htranslation & Hwalk & Hdenied).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width fmt) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (ram_after := sys_ram sys).
  set (mem_after := board_memory sys).
  assert (Haddressed : exists fault_va data_trace, forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) (scalar_store_payload w value)
        (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem_after) tr).
  { destruct Hdenied as [Hdeny | (Hrange & fault & Hdeny)].
    1: exists va, walk.
    2: exists (scalar_fault_address va pa fault), walk.
    all: intros entry postfetch Hentry Hcache Hcontrols _ _.
    all: destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
    all: assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    all: pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp)
      as Hregisters.
    all: destruct (scalar_source_direct_translation_runs_sail board cfg postfetch entry (sys_rom sys)
      (sys_ram sys) AccStore va walk pa tlb_data Hentry Hcache Hregisters Sv39PermStore
      (fun _ => Hukte) Hsse Hpbmt
      (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry (sys_ram sys)
        (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hpma)
        (R_hart_pmp _ _ Hentry) Hpmp Hhtif) Htranslation Hwalk)
      as (body & ttrans & Htranslate & Hbody & Hdata_cache & Hframe).
    all: destruct (sail_scalar_is_vmem_active_board board (board_memory sys) cs eff entry Hregisters)
      as (tpage & Hpage).
    all: pose proof (scalar_paging_registers_from_hart (set_tlb postfetch tlb_data) body eff
      Hbody Hpaging Hsatp) as Hbody_registers.
    all: destruct (sail_scalar_is_vmem_active_board board (board_memory sys) cs eff body Hbody_registers)
      as (tfault & Hfault).
    all: assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
      scalar_exact_board_pma_regions 0x80000000) by (rewrite Hframe by discriminate; exact Hpma).
    all: assert (Hbody_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) body =
      None) by (rewrite Hframe by discriminate; exact Hhtif).
    all: set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    all: set (payload := scalar_store_payload w value).
    all: pose proof (scalar_store_payload_agrees w value) as Hpayload.
    all: pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    all: pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv
      AccStore va walk pa tlb_data Htranslation) as Hsafe.
    all: pose proof (scalar_sail_board_ram_trace_routes 0x80000000 _ _ _ Hsingle
      (scalar_successful_ram_transactions_routable board _ _ _ Hsafe Hwalk) Hwalk) as Hroute.
    1: destruct (scalar_exact_board_misaligned_store_initial_pma_denied
      0x80000000 cs priv tlb tlb_data entry body (sys_rom sys) (sys_ram sys)
      va pa w (width_bytes_Z w) ai payload walk tpage ttrans tfault Hsize Halign
      (or_intror (conj eq_refl Hplan)) Htable eq_refl ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity) (R_hart_pmp _ _ Hbody) Hpmp
      Hdeny Htranslation Hwalk Hpage Htranslate Hfault) as (tr & Hstore & _ & _ & Hbody_run).
    2: assert (Hnat : Z.to_nat (width_bytes_Z w) = width_bytes w)
      by (unfold width_bytes_Z; apply Nat2Z.id).
    2: rewrite <- Hnat in Hrange, Hdeny.
    2: destruct (scalar_exact_board_misaligned_store_initial_pmp_denied
      0x80000000 cs priv tlb tlb_data entry body (sys_rom sys) (sys_ram sys)
      va pa fault w (width_bytes_Z w) ai payload walk tpage ttrans tfault Hsize Halign
      (or_intror (conj eq_refl Hplan)) Htable Hbody_htif eq_refl ltac:(unfold ai, Sail.access_is_gva; destruct eff; reflexivity) (R_hart_pmp _ _ Hbody) Hpmp
      Hrange Hdeny Htranslation Hwalk Hpage Htranslate Hfault) as (tr & Hstore & _ & _ & Hbody_run).
    all: cbv beta iota zeta in Hstore.
    all: fold payload in Hpayload.
    all: rewrite Hpayload in Hstore.
    all: exists body, tr; exact (conj Hstore (conj Hroute
      (conj Hbody (conj Hdata_cache (conj Hframe Hbody_run))))). }
  destruct Haddressed as (fault_va & data_trace & Haddressed).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hclint Hhartid)
      as (body & t_store & Hstore & Hbusroute & Hrelated & Hcache' & Hframe & Hwrite).
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true w rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)).
    pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) ai (ST.Virtaddr va)
      (scalar_store_payload w value) error
      (entry, mem) (entry, mem) (body, mem_after) t_addr t_store Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w value) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (body, mem_after) (t_info ++ t_addr ++ t_store)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    assert (Hexec : exists tr,
      sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
        (entry, mem) (Sail.with_excinst_offset error (ST.Virtaddr va))
        (body, mem_after) tr).
    { destruct fmt.
      - eapply scalar_exact_board_fp32_execute_from_virtual_write_fault; eassumption.
      - eapply scalar_exact_board_fp64_execute_from_virtual_write_fault; eassumption. }
    destruct Hexec as [tr Hexec].
    exists body, tr. exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_raw_fp_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw fmt ExcStoreAccessFault fault_va
    ram_after (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & tr & Hproof);
      exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [constructor|]; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys ram_after)).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram ram_after (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys ram_after). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_singleton_misaligned_protection_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

