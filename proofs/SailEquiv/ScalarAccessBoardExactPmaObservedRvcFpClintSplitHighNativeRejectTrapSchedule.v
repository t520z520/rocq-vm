(** * Replay a compressed FP load with a CLINT low read and high native-width device rejection *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode
  ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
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
  ScalarAccessBoardExactPmaRvcClintSplitHighNativeRejectCallback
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


Definition scalar_exact_board_observed_rvc_fp_clint_split_high_native_reject_trap_input i s mem : Prop :=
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
        let first := (4096 - bv_unsigned va mod 4096) in
        w = W8 /\
        first < width_bytes_Z w /\
        is_aligned va W8 = false /\
        translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = true /\
        exists walk_low pa_low mid_tlb walk_high pa_high tlb_high second,
          let cs := hart_csr h in
          let priv := hart_priv h in
          let eff := effective_priv cs priv AccLoad in
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          first = 4 /\
          fst second = @add_vec_int 64 va first /\
          translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          scalar_uniform_width pa_low 4%nat = W4 /\
          scalar_clint_window pa_low 4 /\
          ~ scalar_clint_native_register_rejected pa_low W4 /\
          pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
          bus_txns_step bus walk_low sys sys /\
          translate_addr_direct cfg cs mid_tlb priv AccLoad (@add_vec_int 64 va first) walk_high (TransOk pa_high tlb_high) /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true /\
          scalar_clint_window pa_high 4 /\
          scalar_clint_native_register_rejected pa_high W4 /\
          bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
          bus_txns_step bus walk_high sys sys.

Theorem scalar_exact_board_observed_rvc_fp_clint_split_high_native_reject_trap_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_rvc_fp_clint_split_high_native_reject_trap_input.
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
    as (rs & rd & imm & Hdecode16 & Hfmtwidth & Hcross & Hmisaligned & Hpaged & walk_low & pa_low & mid_tlb & walk_high & pa_high & tlb_high & second
      & Hpaged_split & Hfirst & Hfault_va & Hlow & Hserved_low & Hwidth_low
      & Hwindow_low & Hreject_low & Hpmp_accept_low & Hroute_low & Hhigh & Hpmp_accept_high & Hwindow_high & Hnative_reject_high & Hserved_high & Hroute_high).
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb fetched t_fetch
    half rd rs imm Hboundary Hmatch Hfs Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (first := (4096 - bv_unsigned va mod 4096)) in *.
  set (width := width_bytes_Z (scalar_fp_access_width Fp64)) in *.
  assert (Hbounds : 0 < first < width).
  { split; [|exact Hcross]. unfold first.
    pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)).
  { assert (Hwidth_range : 1 <= width <= 8) by (cbv [width scalar_fp_access_width width_bytes_Z width_bytes]; lia).
    pose proof (sail_scalar_page_split va width Hwidth_range) as Hpage.
    unfold scalar_first_page_bytes in Hpage. fold first in Hpage. now rewrite Z.min_r in Hpage by lia. }
  set (data_shape := scalar_exact_board_clint_split_w8_native_reject_data_shape walk_low walk_high pa_low pa_high).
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
        (LoadFault ExcLoadAccessFault (fst second) tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception (fst second), sail_pc body)))
        (body, board_memory sys) t_read).
  { intros entry; cbn. intros Hentry Hcache Hcontrols Hclint Hmhartid.
    assert (Hhigh_fault_va : translate_addr_direct cfg (hart_csr h) mid_tlb (hart_priv h)
      AccLoad (fst second) walk_high (TransOk pa_high tlb_high)).
    { rewrite Hfault_va. exact Hhigh. }
    destruct (scalar_exact_board_clint_split_w8_native_reject_fault_callback
      h sys va pa_low pa_high second walk_low walk_high tlb ic mid_tlb tlb_high
      Hmisaligned Hpaged Hpaged_split Hlow Hwidth_low Hwindow_low Hreject_low
      Hpmp_accept_low Hhigh_fault_va Hwindow_high Hnative_reject_high Hpmp_accept_high Hserved_low Hserved_high Hroute_low Hroute_high
      Hpaging Hsatp Hpmp entry Hentry Hcache Hcontrols Hclint Hmhartid)
      as (body & tlb2 & exception & data_txns & t_read & Hexception & Hshape &
          Hload & Hbus & Hbody & Hbody_cache & Hframe & Hread).
    exists body, tlb2, exception, data_txns, t_read.
    split; [exact Hshape|].
    split; [exact Hexception|].
    split; [exact Hload|].
    split; [exact Hbus|].
    split; [exact Hbody|].
    split; [exact Hbody_cache|].
    split; [exact Hframe|exact Hread]. }
  destruct (@scalar_exact_board_observed_rvc_fp_load_from_routed_virtual_fault SailFloatOps
    sys h s (input_step_no i) half Fp64 rs rd imm compressed ExcLoadAccessFault (fst second) data_shape
    tlb ic txns fetched t_fetch waiting final final_mem trace cause target
    Hdecode16 HC Hdecode Hexecute Hfs Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp
    (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) (fun _ => HpmmM))
    Hcanonical Hepc Hsd (fun exc' _ => conj (fun _ => Hgva) (Hvec (exception_code exc'))) Hfixed Hobserved)
    as (trapped & data_txns & Hcause & Htarget & Hshape & Hround).
  destruct Hshape as (v_low & Hdata_shape).
  rewrite Hfault_va in Htarget.
  rewrite Hdata_shape in Hround.
  destruct Hround as (Hlabel & Hwaiting' & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false cause target)
    (txns ++ data_txns)).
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
      * right. exists sys. unfold obs. rewrite Hdata_shape. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.
