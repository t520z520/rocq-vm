(** * Replay a bare aligned compressed FP load with a SIG access fault *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBareAlignedLoadAddressTrap
  ScalarAccessAlignedSource ScalarAccessPaging MemComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaTranslationReflect.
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
  ScalarAccessBoardExactPmaObservedRvcFpRoutedVirtualFault
  ScalarAccessBoardExactPmaBareAlignedSigLoadDeviceFaultBody
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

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

Definition scalar_exact_board_observed_rvc_fp_bare_aligned_sig_load_fault_input i s mem : Prop :=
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
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccLoad in
        is_aligned va w = true /\
        translation_active cs eff = false /\
        range_contains sail_sig_base sail_sig_size va w = true.

Theorem scalar_exact_board_observed_rvc_fp_bare_aligned_sig_load_fault_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_bare_aligned_sig_load_fault_input.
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
    as (rs & rd & imm & Hdecode16 & Haligned & Hactive & Hrange).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (w := scalar_fp_access_width Fp64) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccLoad) in *.
  assert (Hreject : scalar_sig_load_register_rejected va w) by (intro Hwidth; discriminate Hwidth).
  set (suffix := if pmp_check (csr_pmp cs) eff va w AccLoad
                 then [scalar_sig_load_rejected_txn va w] else []).
  assert (Hkind : scalar_address_exception ExcLoadAccessFault (ST.E_Load_Access_Fault tt))
    by constructor.
  destruct (@scalar_exact_board_observed_rvc_fp_load_from_routed_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed ExcLoadAccessFault va
    (fun data => data = suffix) tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm eff (fun _ => HpmmM)) ltac:(
      intros entry postfetch ai Hentry Hcache Hcontrols Hclint Hmhartid;
      unfold suffix;
      destruct (pmp_check (csr_pmp cs) eff va w AccLoad) eqn:Hallow;
      [ pose proof (scalar_exact_board_bare_aligned_sig_load_device_fault_body
          postfetch sys va w Haligned Hrange Hreject Hactive Hallow Hpaging Hsatp Hpmp)
          as Hbody;
        destruct (Hbody entry Hentry Hcache Hmhartid Hclint Hcontrols)
          as (body & data & devices & tread & [Hdata _] & Hread & Hload & Hbus &
            _ & Hrelated & Hcache' & Hframe);
        exists body, tlb, (ST.E_Load_Access_Fault tt), data, tread;
        exact (conj Hdata (conj Hkind (conj Hload (conj Hbus (conj Hrelated
          (conj Hcache' (conj Hframe Hread)))))))
      | assert (Hdenied : pmp_check (csr_pmp cs) eff va w AccLoad = false \/
          pma_check_access cfg va w AccLoad false false = None) by (left; exact Hallow);
        pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp)
          as Hregisters;
        destruct (scalar_exact_board_bare_aligned_load_address_protection_denied 0x80000000
          cs (hart_priv h) tlb entry (sys_rom sys) (sys_ram sys) va w
          ltac:(lia) Hregisters Hactive Haligned (R_hart_pmp _ _ Hentry) Hpmp
          (scalar_exact_board_sv39_pma _ _ Hcontrols) Hdenied)
          as (tread & Hread);
        assert (Hload : load_scalar_using translate_addr_direct cfg cs (hart_priv h)
          [] tlb va w [] (LoadFault ExcLoadAccessFault va tlb)) by
          (unfold load_scalar_using; rewrite Haligned, andb_false_r, split_access_chunks_aligned;
           [apply LoadChunks_Fault; eapply LoadChunk_PmpPmaFault with (pa := va);
            [apply TransDirect_Bare; exact Hactive|exact Hdenied]
           |now apply ScalarAccessAlignedSource.scalar_aligned_remainder]);
        exists entry, tlb, (ST.E_Load_Access_Fault tt), [], tread;
        cbn zeta;
        split; [reflexivity|]; split; [exact Hkind|]; split; [exact Hload|];
        split; [apply BusTxns_Nil|]; split;
        [change (R_hart (set_tlb (set_icache (set_tlb h tlb) ic) tlb) entry);
         replace (set_tlb (set_icache (set_tlb h tlb) ic) tlb)
           with (set_icache (set_tlb h tlb) ic) by (destruct h; reflexivity);
         exact Hentry
        |split; [exact Hcache|]; split; [intros; reflexivity|exact Hread]] ])
    Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & data & _ & _ & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false cause target)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        now apply scalar_exact_board_silent_steps_reachable.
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
