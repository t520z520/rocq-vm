(** * Match a bare compressed FP store fault at the SIG version register *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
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
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreExecutionFault
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFpTranslatedSigVersionStoreWidthFaultBody
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessSetupPmm.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStorePmpFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpBareSigStoreExecuteWrapper.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaFpBareAlignedStoreProtection
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenRamFault
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = true /\
        translation_active cs eff = false /\
        va = scalar_board_sig_version_write_pa_focused.

Definition scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfs & half & txns & tlb & ic & rs & src & imm
    & Hfetch & Hbus & Hdecode16 & Haligned_store & Hactive & Hsig).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (pa := scalar_board_sig_version_write_pa_focused).
  set (data_trace := if pmp_check (csr_pmp cs) eff va W8 AccStore then
    [(BusStore pa W8 (le_bytes_to_word64 (word_to_le_bytes W8 value)), BusFault)]
    else []).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcanonical : forall entry,
    R_hart (set_icache (set_tlb h tlb) ic) entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body,
      R_hart (set_tlb (set_icache (set_tlb h tlb) ic) tlb) body /\
      R_scalar_direct_translation_cache tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault ExcStoreAccessFault va [] tlb) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
      exists tr, sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) tr).
  { intros entry Hentry Hcache Hentrycontrols Hpmm' HS Hhartid.
    pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
    set (postfetch := set_icache (set_tlb h tlb) ic).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp)
      as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry
      (board_memory sys) true W8 rs imm Hentry Hstatus Hregisters HS Hpmm')
      as (t_info & t_addr & _ & Hinfo & Haddr & _).
    assert (Hwrite_store : exists t_write,
      sail_run handle
        (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
          (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
            ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg entry,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc entry)))
        (entry, board_memory sys) t_write /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault ExcStoreAccessFault va [] tlb) /\
      bus_txns_step bus data_trace sys sys).
    { unfold data_trace.
      destruct (pmp_check (csr_pmp cs) eff va W8 AccStore) eqn:Hallow.
      - assert (Hallow_pa : pmp_check (csr_pmp cs) eff pa W8 AccStore = true).
        { unfold pa. rewrite <- Hsig. exact Hallow. }
        pose proof (scalar_exact_board_bare_sig_fsd_rejected_vmem_write_addr
          postfetch sys imm rs src entry) as Hrejected.
        cbv zeta in Hrejected.
        specialize (Hrejected Hsig Haligned_store Hactive Hallow_pa
          Hsingle Hpaging Hsatp Hstatus Hpmp Hentry Hcache HS Hpmm' Hhartid Hentrycontrols).
        destruct Hrejected as (t_write & Hwrite).
        destruct (scalar_source_bare_sig_fsd_store_width_fault cs priv tlb va value sys
          Haligned_store Hactive Hsig Hallow Hsingle) as (Hstore & Hdata_route).
        exists t_write. exact (conj Hwrite (conj Hstore Hdata_route)).
      - destruct (scalar_exact_board_fp_bare_aligned_store_protection_denied sys postfetch entry va W8 value
          Haligned_store Hactive Hentry Hregisters
          (scalar_exact_board_sv39_pma _ _ Hentrycontrols) Hpmp (or_introl Hallow))
          as (t_write & Hwrite & Hstore).
        exists t_write. split; [exact Hwrite|]. split; [exact Hstore|constructor]. }
    destruct Hwrite_store as (t_write & Hwrite & Hstore & Hdata_route).
    destruct (scalar_exact_board_bare_sig_fsd_execute_from_write_addr_fault
      postfetch entry entry (board_memory sys) (board_memory sys) rs src imm va va
      t_info t_addr t_write Hentry Hinfo Haddr Hwrite) as (tr & Hexec).
    exists entry. split.
    - change (R_hart postfetch entry). exact Hentry.
    - split.
      + exact Hcache.
      + split.
        * intros r Hneq. reflexivity.
        * split; [exact Hstore|]. split; [exact Hdata_route|].
          now exists tr. }
  assert (Hsame : scalar_source_board_ram sys (sys_ram sys) = sys) by (destruct sys; reflexivity).
  destruct (@scalar_exact_board_observed_rvc_fp_store_from_routed_written_ram_fault_classified SailFloatOps
    sys h s (input_step_no i) half Fp64 rs src imm compressed ExcStoreAccessFault va (sys_ram sys) (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcanonical entry Hentry Hcache Hentrycontrols Hpmm' HS Hhartid)
        as (body & Hrelated & Hcache' & Hframe & Hstore & Hbusroute & tr & Hexec);
      exists body, tlb, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [constructor|];
      rewrite Hsame;
      exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))))
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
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
        destruct Hmatch as (Hsource & Hsource_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists sys. now rewrite Hsame in Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_bare_sig_version_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

