(** * Replay compressed FP loads with a successful memory fragment and a high fragment denied by PMA or memory PMP *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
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
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmaFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultBodyWidth
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedBootRomEndLoadSource
  ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaObservedRvcFpRoutedVirtualFault ScalarAccessSourceGeometry ScalarAccessGeometry
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAnyProtectionFaultBody
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect ClintEquiv_Profile
  ScalarAccessOrdinaryTrapHandler PCBridge ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_rvc_fp_memory_high_protection_fault_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc cause target,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause target) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs rd (imm : bv 12),
        decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        is_aligned va W8 = false /\
        translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true /\
        exists walk_low pa_low mid_tlb walk_high pa_high tlb_high second from_rom len fault_va,
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccLoad in
          scalar_virtual_ranges true va W8 = [(va, len); second] /\
          translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
          translate_addr_direct cfg cs mid_tlb priv AccLoad (fst second) walk_high (TransOk pa_high tlb_high) /\
          ((pma_check_range cfg pa_high (Z.of_nat (snd second)) AccLoad false false = None /\
            fault_va = fst second) \/
           (exists high_rom fault,
            scalar_exact_board_memory_range_pmp_denied high_rom cs eff pa_high (snd second) fault /\
            fault_va = scalar_fault_address (fst second) pa_high fault)) /\
          bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_observed_rvc_fp_memory_high_protection_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_memory_high_protection_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hfs & Hadmit) Hrun.
  destruct Hmachine as [Hboundary HpmmM].
  pose proof Hboundary as Hinvariant.
  destruct Hboundary as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fault_priv & context & fault_pc & cause & target
      & Hobserved & Htyped & Hcompressed & Hroute).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Htyped, Hobserved.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause target
    (ST.Trap (fault_priv, context, fault_pc)) info Hinvariant Hfixed Hobserved Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace cause target Hboundary Hwait Hfixed Hobserved) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _ & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct (Hroute half Hbits sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (rs & rd & imm & Hdecode16 & Hmisaligned & Hpaged & walk_low & pa_low & mid_tlb & walk_high & pa_high & tlb_high & second & from_rom & len & fault_va
      & Hpaged_split & Hlow & Hserved_low & Hmemory
      & Hhigh & Hdenied & Hserved_high).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (data_shape := fun data => exists reads_low reads_high,
    data = (walk_low ++ reads_low) ++ (walk_high ++ reads_high)).
  assert (Hcanonical : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad);
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception ExcLoadAccessFault exception /\
      load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb va W8 data_txns
        (LoadFault ExcLoadAccessFault fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, board_memory sys) t_read).
  { intros entry postfetch ai Hentry Hcache Hcontrols Hclint Hmhartid.
    assert (Hsingle : scalar_source_single_hart sys).
    { exact (scalar_exact_boundary_single_hart _ _ _ _ Hboundary). }
    pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
      Hsingle Hlow Hserved_low) as Hroute_low.
    pose proof (scalar_exact_board_data_walk_routes _ _ _ _ _ _ AccLoad _ sys
      Hsingle Hhigh Hserved_high) as Hroute_high.
    assert (Hbody : scalar_exact_board_translated_load_access_fault_body
        sys postfetch va fault_va W8 tlb_high (fun data _ => data_shape data)).
    { destruct Hdenied as [[Hpma ->] | (high_rom & fault & Hdeny & ->)].
      - pose proof (scalar_exact_board_translated_memory_low_high_pma_fault_body_width
          from_rom postfetch sys va pa_low pa_high W8 len second walk_low walk_high mid_tlb tlb_high
          Hmisaligned Hpaged Hpaged_split Hlow Hmemory Hsingle Hhigh Hpma Hserved_low
          Hserved_high Hroute_low Hroute_high Hpaging Hsatp Hpmp) as Hcase.
        intros regs Hr Hc Hid Hcl Hct.
        destruct (Hcase regs Hr Hc Hid Hcl Hct) as (out & data & dev & t & (reads & Hdata & _) & Hrest).
        exists out, data, dev, t. split; [|exact Hrest].
        exists reads, []. now rewrite app_nil_r.
      - pose proof (scalar_exact_board_translated_memory_low_high_pmp_fault_body_width
          from_rom high_rom postfetch sys va pa_low pa_high fault W8 len second walk_low walk_high mid_tlb tlb_high
          Hmisaligned Hpaged Hpaged_split Hlow Hmemory Hsingle Hhigh Hdeny Hserved_low
          Hserved_high Hroute_low Hroute_high Hpaging Hsatp Hpmp) as Hcase.
        intros regs Hr Hc Hid Hcl Hct.
        destruct (Hcase regs Hr Hc Hid Hcl Hct)
          as (out & data & dev & t & (reads_low & reads_high & prefix_len & Hdata & _) & Hrest).
        exists out, data, dev, t. split; [now exists reads_low, reads_high | exact Hrest]. }
    destruct (Hbody entry Hentry Hcache Hmhartid Hclint Hcontrols)
      as (body & data & devices & t & Hdata &
        Hread & Hload & Hbus & _ & Hrelated & Hcache' & Hframe).
    exists body, tlb_high, (ST.E_Load_Access_Fault tt), data, t.
    split; [exact Hdata|].
    split; [constructor|].
    exact (conj Hload (conj Hbus (conj Hrelated (conj Hcache' (conj Hframe Hread))))). }
  destruct (@scalar_exact_board_observed_rvc_fp_load_from_routed_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed ExcLoadAccessFault fault_va data_shape
    tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hcanonical Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & data_txns & Hcause & Htarget & Hshape & Hround).
  destruct Hshape as (reads_low & reads_high & Hdata_shape).
  rewrite Hdata_shape in Hround.
  destruct Hround as (Hlabel & Hwaiting' & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false cause target)
    (txns ++ ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)))).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hbus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists sys. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.
