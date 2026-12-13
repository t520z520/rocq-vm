(** Source replay for a misaligned integer W2 STORE rejected by SIG or PMP. *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintTranslatedSecondStoreFaultAfterRamFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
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
  ScalarAccessBoardExactPmaRawIntegerRoutedWrittenRamFault XRegBridge
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreFromWalk
  ScalarAccessBoardExactPmaDataWalkRouteTotal ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedSigMisalignedW2NativeStoreFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedSigMisalignedW2StorePmpFaultFromWalk
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessFaultAddress.

Definition scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        let rs := bv_extract 15 5 raw in
        let src := bv_extract 20 5 raw in
        let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        raw = encode_store W2 imm rs src /\
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va W2 = false /\
        exists pa walk tlb_data,
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
          bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
          range_contains sail_sig_base sail_sig_size pa W2 = true.

Definition scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & raw & txns & tlb & ic &
    Hfetch & Hbus & Hopcode & Halign & pa & walk & tlb_data & Htranslation & Hwalk & Hrange).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_xreg h src).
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
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W2
        (word_to_le_bytes W2 value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z W2) (scalar_store_payload W2 value)
        (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem_after) tr).
  { assert (Hpa_align : is_aligned pa W2 = false).
    { rewrite (scalar_exact_board_translated_alignment_eq cs priv AccStore tlb
        va walk pa tlb_data W2 Htranslation). exact Halign. }
    assert (Hreject : scalar_sig_native_store_target pa (scalar_uniform_width pa 2)
      = ScalarSigRejected).
    { destruct (scalar_sig_native_store_target pa (scalar_uniform_width pa 2))
        eqn:Htarget; try reflexivity.
      all: exfalso.
      all: assert (Haccepted : scalar_sig_native_store_target pa
        (scalar_uniform_width pa (width_bytes W2)) <> ScalarSigRejected)
        by (cbn [width_bytes]; rewrite Htarget; discriminate).
      all: destruct (scalar_sig_misaligned_store_first_native_register pa W2 Hpa_align Haccepted)
        as [Hwidth_eq _]; discriminate. }
    pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa 2 pma_mmio_attrs))
      as [denied |] eqn:Hdenied.
    - exists (scalar_fault_address va pa denied), walk.
      intros entry postfetch Hentry Hcache Hcontrols _ Hid.
      destruct (scalar_exact_board_sig_misaligned_w2_store_first_pmp_fault_from_walk
        va pa denied value postfetch entry tlb_data walk sys Halign Hrange Hdenied
        Htranslation Hwalk Hsingle Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & t_walk & tr & _ & Hrelated & Hcache' & Hframe & Hwrite & Hsource & Hroute).
      exists body, tr.
      replace (scalar_source_board_ram sys ram_after) with sys
        by (unfold ram_after; destruct sys; reflexivity).
      exact (conj Hsource (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))).
    - set (chunk := scalar_uniform_width pa 2).
      set (payload := le_bytes_to_word64 (firstn (width_bytes chunk) (word_to_le_bytes W2 value))).
      exists va, (walk ++ [(BusStore pa chunk payload, BusFault)]).
      intros entry postfetch Hentry Hcache Hcontrols _ Hid.
      destruct (scalar_exact_board_sig_misaligned_w2_native_store_fault_from_walk
        va pa value postfetch entry tlb_data walk sys Halign Hrange Hreject Hdenied
        Htranslation Hwalk Hsingle Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & tr & Hrelated & Hcache' & Hframe & Hwrite & Hsource & Hroute).
      exists body, tr.
      replace (scalar_source_board_ram sys ram_after) with sys
        by (unfold ram_after; destruct sys; reflexivity).
      exact (conj Hsource (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe Hwrite))))). }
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
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W2
        (word_to_le_bytes W2 value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys ram_after) /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z W2)))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem_after) tr).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hclint Hhartid)
      as (body & t_store & Hstore & Hbusroute & Hrelated & Hcache' & Hframe & Hwrite).
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W2 rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    set (ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va).
    destruct (sail_rX_bits_runs reject_effects entry src) as (tr & Hread0).
    rewrite <- (R_hart_xregs postfetch entry Hentry src) in Hread0.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread0) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T e [regs physical]; reflexivity) imm (ST.Regidx rs) (ST.Regidx src) W2 value ai
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body) ctx (sail_pc body)
      (entry, mem) (entry, mem) (entry, mem) (body, mem_after) tr t_info t_addr t_store
      Hread Hinfo Haddr Hwrite) as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    exists body, (tr ++ t_info ++ t_addr ++ t_store).
    exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_raw_integer_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw W2 ExcStoreAccessFault fault_va
    ram_after (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & tr & Hproof);
      exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [exact ScalarAccessStore|]; exact Hproof)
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

Theorem scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_misaligned_sig_w2_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

