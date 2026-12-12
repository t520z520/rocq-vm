(** * Replay compressed floating-point stores that commit a RAM word and then a CLINT word *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From SailStdpp Require Import MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import MemComposition SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism BoundaryOutcomeAgreement MacroSchedule SeqMacroOutcome
  ScalarAccessLoadRawDecode ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardControls ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaCompressedClintWideLoadData.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredCompressedFetch JumpAlignment SailRun ScalarAccessFpStoreExecution
  ScalarAccessBoardExactPmaTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedRvcFpTranslatedClintStoreFromFetch
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreSuccess
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondStoreAfterRamFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondWord
  ScalarAccessBoardExactPmaClintWordStore ScalarAccessBoardExactPmaMsipStore
  ScalarAccessBoardExactPmaTimerW4Commit SailIrqUpdate
  ScalarAccessSetupPmm ScalarAccessVirtualEntry
  ScalarAccessFpStoreExecution ScalarAccessBoardClintMacroSchedule SigEquiv HartStateEquiv
  ScalarAccessDirectTranslationCache ScalarAccessExecuteStore
  ScalarPagingProfilePreservation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessSourceBoardMacro
  ScalarAccessBoardBoundary ScalarAccessPointerMask SailBoardInputs
  SailRun SailEarlyReturn ClockBridge PCBridge ScalarAccessBoardScalarSetup FenceEquiv
  ScalarAccessSourceRamTrace ClintEquiv_Profile PmpEquiv ScalarAccessWriteRangeSource
  ScalarAccessBoardExactPmaFpClintSplitStoreExecuteRoute SailScalarPhysicalBus.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledProjection.

Definition scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None /\
    fp_enabled (hart_csr h) = true /\
    exists half fetch_txns tlb ic rs src (imm : bv 12)
      second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let ram_after := mem_write_bytes (sys_ram sys) pa_low
          (firstn 4 (word_to_le_bytes W8 (read_freg h src))) in
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        is_aligned va W8 = false /\
        translation_active cs eff = true /\
        scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
        translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa_low tlb_mid) /\
        scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
        sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
        translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
          (TransOk pa_high tlb_data) /\
        scalar_clint_window pa_high 4 /\
        ~ scalar_clint_native_register_rejected pa_high W4 /\
        pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
        bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
        bus_txns_step ram_bus walk_high ram_after ram_after /\
        (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_input `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_case sys h.

Theorem scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    scalar_exact_board_source_labelled_round sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hboundary Hexit Htick Hcase Hrun.
  destruct Hcase
    as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
      & second & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
      & Hfetch & Hbus & Hdecode16 & Hmisaligned & Hactive_translation & Hplan
      & Hlow & Hallow_low & Hrange_low & Hhigh & Hclint_window & Haccept_high & Hallow_high
      & Hwalk_low & Hwalk_high & Hpreserve).
  rewrite Hexit, Htick in Hrun.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys)
    Hexact Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatching).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hexact Hmatching Hfp Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (low_bytes := firstn 4 (word_to_le_bytes W8 value)).
  set (ram_after := mem_write_bytes (sys_ram sys) pa_low low_bytes).
  set (written := scalar_source_board_ram sys ram_after).
  set (payload_high := le_bytes_to_word64 (firstn 4
    (firstn 4 (skipn 4 (word_to_le_bytes W8 value))))).
  set (high_data := scalar_store_payload W4 payload_high).
  set (post := if decide (pa_high = scalar_clint_word_address ScalarClintWordMsip0)
    then scalar_source_write_msip0 written (zext64 high_data)
    else scalar_source_write_clint_timer_word true false written high_data).
  set (data_txns := walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)
    ++ walk_high ++ [(BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0))]).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  assert (Hcallback : forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_sail_board_devices sys entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    scalar_pmm_disabled entry eff ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs (hart_priv h) [] tlb va W8
        (word_to_le_bytes W8 value) data_txns (StoreOk [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys post /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys) Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory (sys_rom sys) ram_after) tr /\
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      R_sail_board_devices post body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        ST.register_lookup r body = ST.register_lookup r entry)).
  { intros entry Hentry Hcache Hcontrols [Hclint Hsignals] HS Hhartid Hentry_pmm.
    destruct (scalar_exact_board_translated_ram_low_clint_high_store_from_walks
      postfetch sys entry va pa_low pa_high second walk_low walk_high tlb_mid tlb_data value
      Hmisaligned Hactive_translation Hplan Hlow Hallow_low Hrange_low Hhigh
      Hclint_window Haccept_high Hallow_high Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache
      Hpaging Hsatp Hcontrols Hhartid Hlegal)
      as (mid & high & body & committed & t_low & t_high & t_store & _ & _ & _ & _
        & Hwrite & Hstore & Hroute & Heffect & _ & Hrelated & Hbody_cache & Hbody_clint
        & Hcommitted & Hframe).
    assert (Hpost : committed = post).
    { change (scalar_exact_board_timer_effect written
        (BusStore pa_high W4 payload_high, BusOk (Z_to_bv 64 0)) committed) in Heffect.
      pose proof (scalar_clint_translated_accepted_second_word cfg cs tlb_mid (hart_priv h)
        AccStore va 4 second walk_high pa_high tlb_data Hplan Hhigh Hclint_window Haccept_high)
        as Haccepted_address.
      unfold post, high_data.
      exact (scalar_exact_board_timer_effect_w4_commit_at_address
        written pa_high payload_high committed Heffect Haccepted_address). }
    subst committed.
    set (mem := board_memory sys).
    set (mem_after := mkSailPhysicalMemory (sys_rom sys) ram_after).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W8 rs imm
      Hentry Hstatus Hregisters HS Hentry_pmm) as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    pose proof (sail_vmem_write_explicit_success handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
      (scalar_store_payload W8 value) (entry, mem) (entry, mem) (body, mem_after)
      t_addr t_store Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
        (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Ok true) (body, mem_after) (t_info ++ t_addr ++ t_store)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    destruct (fp64_execute_from_virtual_write_success
      postfetch entry mem body mem_after rs src imm _ Hentry Hvirtual) as (tr & Hexec).
    change (sail_run (sail_scalar_physical_effects board)
      (ScalarAccessExecuteStore.Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      ScalarAccessExecuteStore.Sail.RETIRE_SUCCESS
      (body, mkSailPhysicalMemory (sys_rom sys) ram_after) tr) in Hexec.
    assert (Hdevices : R_sail_board_devices post body).
    { constructor; [exact Hbody_clint|].
      rewrite Hcommitted. change (R_sail_sig (sys_sig sys) body).
      unfold R_sail_sig in *. now rewrite !Hframe by discriminate. }
    exists body, tr. exact (conj Hstore (conj Hroute
      (conj Hexec (conj Hrelated (conj Hbody_cache (conj Hdevices Hframe)))))). }
  destruct (scalar_exact_board_observed_rvc_fp_store_from_routed_success
    sys h s (input_step_no i) half rs src imm compressed post data_txns
    tlb ic tlb_data fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hexact Hwait Hnone Hmatching ltac:(unfold post; destruct decide; reflexivity)
    ltac:(unfold post; destruct decide; reflexivity)
    ltac:(intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hlookup;
      assert (Hpmm_entry : scalar_pmm_disabled entry eff);
      [eapply scalar_board_controls_frame_pmm; [|exact Heffective_pmm];
        intros r Hin; unfold scalar_board_control_registers in Hin;
        repeat destruct Hin as [<-|Hin]; try contradiction;
        apply Hlookup; reflexivity || discriminate|];
      destruct (Hcallback entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hpmm_entry)
        as (body & tr & Hstore & Hroute & Hexec & Hrelated & Hbody_cache & Hbody_devices & Hframe);
      assert (Hpost_ram : sys_ram post = ram_after)
        by (unfold post; destruct decide; reflexivity);
      assert (Hrun_post : sail_run (sail_scalar_physical_effects board)
        (ScalarAccessExecuteStore.Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        ScalarAccessExecuteStore.Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram post)) tr)
        by (rewrite Hpost_ram; exact Hexec);
      assert (Hpostfetch : set_tlb postfetch tlb_data = set_icache (set_tlb h tlb_data) ic)
        by (unfold postfetch; destruct h; reflexivity);
      rewrite Hpostfetch in Hrelated;
      exists body, tr;
      split; [exact Hstore|];
      split; [exact Hroute|];
      split; [exact Hrun_post|];
      split; [exact Hrelated|];
      split; [exact Hbody_cache|];
      split; [exact Hbody_devices|];
      intros r Htlb Hmsip Hcmp Htime Hsigmsip Hsigmeip Hsigseip Hsigssip;
      exact (Hframe r Htlb Hmsip Hcmp Htime))
    Hrun) as (Hsource & Hwaiting & Hmemory & Houtcome & Hclock & Hnext & Hcontrols).
  set (retired := retire_to (set_icache (set_tlb h tlb_data) ic) (bv_add_Z (hart_pc h) 2)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram post))) in *.
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)).
  split.
  - unfold ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.board_memory.
    assert (Hmem_frame :
      {| sail_boot_rom := sys_rom sys_final; sail_main_ram := sys_ram sys_final |} =
      {| sail_boot_rom := sys_rom sys; sail_main_ram := sys_ram post |}).
    { unfold sys_final, scalar_source_board_tick, scalar_source_board, post.
      destruct decide; reflexivity. }
    exact (eq_trans Hmemory (eq_sym Hmem_frame)).
  -
    split.
  + split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    * destruct Hclock as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hpath).
    * split; [|exact Hnext].
      replace (sys_ram post) with ram_after by (unfold post; destruct decide; reflexivity).
      assert (Hretired_ic : hart_icache retired = ic) by (unfold retired; reflexivity).
      assert (Hfinal_ram : sys_ram sys_final = ram_after).
      { unfold sys_final, scalar_source_board_tick, scalar_source_board, post, ram_after.
        destruct decide; reflexivity. }
      rewrite Hfinal_ram, Hretired_ic.
      apply Hpreserve.
      destruct Hmatching as (Hsource_fetch & Hfetch_bus & _).
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)).
  + destruct Hclock as [[Hsilent _ _] _].
    split; [split; [right; now exists post|exact Hsilent]|now rewrite Hexit].
Qed.
Theorem scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hboundary Hexit Htick (Hadmit sys h eq_refl Hboundary) Hrun).
Qed.

Definition scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccStore in
      let initial := ST.HART_ACTIVE tt in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      fp_enabled cs = true /\
      (forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
       forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        exists rs src (imm : bv 12) second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
          let va := bv_add (read_xreg h rs) (sext64 imm) in
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn 4 (word_to_le_bytes W8 (read_freg h src))) in
          decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
          is_aligned va W8 = false /\
          translation_active cs eff = true /\
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
          translate_addr_direct cfg cs tlb_mid (hart_priv h) AccStore (fst second) walk_high
            (TransOk pa_high tlb_data) /\
          scalar_clint_window pa_high 4 /\
          ~ scalar_clint_native_register_rejected pa_high W4 /\
          pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          bus_txns_step ram_bus walk_high ram_after ram_after /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic)).

Theorem scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_success_source_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_rvc_fp_ram_low_clint_high_store_success_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hfp & Htranslated).
  eapply scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_step;
    [exact Hboundary | exact Hexit | exact Htick | | exact Hrun].
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_compressed_retirement_fetch_matches initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info
    (proj1 Hboundary) Hrun Hobserve ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Htranslated half Hbits fetch_txns tlb ic fetched t_fetch Hmatching)
    as (rs & src & imm & second & pa_low & pa_high & walk_low & walk_high & tlb_mid & tlb_data
      & Hdecode16 & Hmisaligned & Hactive_translation & Hplan & Hlow & Hallow_low & Hrange_low
      & Hhigh & Hclint_window & Haccept_high & Hallow_high & Hwalk_low & Hwalk_high & Hpreserve).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace (proj2 (proj2 (proj1 Hboundary))) Hwait Hrun Hobserve) as Hnone.
  destruct Hmatching as (Hfetch & Hbus & _).
  split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
  exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
    walk_low, walk_high, tlb_mid, tlb_data.
  repeat (first [assumption | progress split]).
Qed.
