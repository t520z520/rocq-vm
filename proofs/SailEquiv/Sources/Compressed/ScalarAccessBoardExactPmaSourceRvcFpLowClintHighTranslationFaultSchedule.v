(** Source replay for a compressed FP load with a served low CLINT range
    followed by a high translation fault. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv FenceEquiv PCBridge ClockBridge MacroSchedule
  PmpEquiv ClintEquiv_Profile
  BoundaryOutcomeAgreement SeqMacroOutcome ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessSourceTranslation ScalarAccessBoardSourceTranslationFault
  ScalarAccessPaging ScalarAccessBoardControls
  ScalarAccessFpLoadExecution ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaRvcFpRoutedVirtualFaultSource
  ScalarAccessBoardExactPmaRvcFpClintLowHighTranslationFaultBodyCallback
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighTranslationFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses BoardMmioTrace
  ScalarAccessRvcFpEnabledDecode ScalarAccessBoardExactPmaSourceLabelledProjection
  ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

Definition scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs rd (imm : bv 12) second pa_low mid_tlb exc walk_low walk_high,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let cs := hart_csr h in
    let priv := hart_priv h in
    let eff := effective_priv cs priv AccLoad in
    is_aligned va W8 = false /\
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    scalar_uniform_width pa_low 4%nat = W4 /\
    scalar_clint_window pa_low 4 /\
    ~ scalar_clint_native_register_rejected pa_low W4 /\
    pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) HpmmM] Hexit Htick Hcase Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & rd & imm
    & second & pa_low & mid_tlb & exc & walk_low & walk_high
    & Hfetch & Hfetch_bus & Hdecode16 & Hmis & Hactive & Hplan & Hlow & Hwidth_low
    & Hwindow_low & Hnot_rejected & Hallow_low
    & Hhigh & Hwalk_low & Hwalk_high).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfp Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccLoad) in *.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb mid_tlb va pa_low AccLoad
    walk_low sys Hsingle Hlow Hwalk_low) as Hroute_low.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; lia).
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs mid_tlb
    priv AccLoad (fst second) walk_high exc (sys_ram sys) Hsize Hhigh Hwalk_high)
    as Hhigh_success.
  pose proof (scalar_successful_ram_transactions_routable board walk_high (sys_ram sys)
    (sys_ram sys) Hhigh_success Hwalk_high) as Hhigh_requests.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk_high sys (sys_ram sys)
    Hsingle Hhigh_requests Hwalk_high) as Hroute_high.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute_high
    by (unfold scalar_source_board_ram; destruct sys; reflexivity).
  set (data_shape := fun txns : list BusTxn => exists v,
    board_mmio_trace board txns = [(BusLoad pa_low W4 RData, BusOk v)]).
  assert (Hcanonical : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      data_shape data_txns /\ board_mmio_trace board data_txns = devices /\
      scalar_address_exception exc exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_txns
        (LoadFault exc (fst second) tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z W8) (ST.Load ST.Data) ai false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception (fst second), sail_pc body)))
        (body, board_memory sys) t_read).
  { eapply (scalar_exact_board_rvc_fp_clint_low_high_translation_fault_body_callback
      (set_icache (set_tlb h tlb) ic) sys va pa_low second
      walk_low walk_high mid_tlb exc).
    - exact Hmis.
    - exact Hactive.
    - exact Hplan.
    - exact Hlow.
    - exact Hwidth_low.
    - exact Hwindow_low.
    - exact Hnot_rejected.
    - exact Hallow_low.
    - exact Hhigh.
    - exact Hwalk_low.
    - exact Hwalk_high.
    - exact Hroute_low.
    - exact Hroute_high.
    - exact Hsingle.
    - exact Hpaging.
    - exact Hsatp.
    - exact Hpmp. }
  destruct (@scalar_exact_board_rvc_fp_load_from_routed_virtual_fault_source_with_callback SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed exc (fst second) data_shape
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hcanonical Hepc Hsd
    (fun exception _ => conj (fun _ => Hgva) (Hvec (exception_code exc))) Hfixed)
    as (trapped & data_txns & devices & _ & Hdevices & Hobserved & Hlabel & _ & Hmem
      & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code exc) (fst second))
    (fetch_txns ++ data_txns)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
          ltac:(lia) Hcoherent Hfetch Hfetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split; [right; now exists sys|].
      destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_rvc_fp_low_clint_high_translation_fault_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
