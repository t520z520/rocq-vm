(** * Source-labelled aligned compressed FP stores to native CLINT W8 registers *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators FunctionalExtensionality.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
From RocqVMProofs.SailEquiv Require Import
  MemComposition SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  SailRunDeterminism BoundaryOutcomeAgreement MacroSchedule SeqMacroOutcome
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardControls ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessPointerMask ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaObservedRvcFpRoutedStoreSuccess ScalarAccessBoardExactPmaFpTranslatedClintStoreRoute
  ScalarAccessBoardExactPmaTimerW4Commit ScalarAccessBoardExactPmaClintNativeStoreRoute
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaRetiredCompressedFetch ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution
  ScalarAccessRawFpMemoryEncoding ScalarAccessExecuteStore ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessBoardClintMacroSchedule ScalarAccessSetupPmm ScalarAccessVirtualEntry
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace ScalarAccessBoardBoundary
  ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardMsipRoute ScalarAccessBoardMtimecmpRoute ScalarAccessBoardMtimeRoute
  ScalarAccessBoardExactPmaMsipStore ScalarAccessBoardExactPmaMtimeStore
  ScalarAccessBoardICacheEviction
  ScalarAccessBoardExactPmaTimerStore ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessPointerMask ScalarAccessBoardScalarSetup ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation ScalarAccessBoardControls ScalarAccessBoardCachePostlude
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace PCBridge ClockBridge IrqEquivUpdateFull
  ICacheBoundary SailPostlude HartStateEquiv FenceEquiv SigEquiv SailBoardInputs ScalarAccessWriteRangeSource
  SailIrqUpdate ClintEquiv_Profile PmpEquiv ScalarAccessBoardExactPmaRetiredCompressedFetch.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_source_rvc_fp_aligned_clint_store_success_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12) pa native walk tlb_data,
    let cs := hart_csr h in
    let eff := effective_priv cs (hart_priv h) AccStore in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
    is_aligned va W8 = true /\
    scalar_virtual_ranges (translation_active cs eff) va W8 = [(va, 8%nat)] /\
    translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa 8 /\
    sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W8 = Some native /\
    scalar_source_single_hart sys /\
    pmp_check (csr_pmp cs) eff pa W8 AccStore = true.

Definition scalar_exact_board_source_rvc_fp_aligned_clint_store_success_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h, mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    scalar_exact_board_source_rvc_fp_aligned_clint_store_success_case sys h.

Lemma scalar_exact_board_timer_effect_w8_commit_at_address sys pa value written :
  scalar_exact_board_timer_effect sys (scalar_source_device_store_txn pa W8 value) written ->
  pa = scalar_board_msip0_write_pa \/ pa = scalar_board_mtimecmp0_write_pa \/
    pa = scalar_board_mtime_write_pa ->
  written = if decide (pa = scalar_board_msip0_write_pa)
    then scalar_source_write_msip0 sys value
    else if decide (pa = scalar_board_mtimecmp0_write_pa)
      then scalar_source_write_mtimecmp0 sys value
      else scalar_source_write_mtime sys value.
Proof.
  intros Heffect _.
  rewrite scalar_source_device_w8_store_txn_agrees in Heffect.
  unfold scalar_source_device_w8_store_txn in Heffect.
  inversion Heffect; subst; simpl in *; try discriminate.
  - rewrite decide_False.
    2: { intro H; vm_compute in H; discriminate. }
    rewrite decide_True by (vm_compute; reflexivity).
    reflexivity.
  - rewrite decide_False.
    2: { intro H; vm_compute in H; discriminate. }
    rewrite decide_False.
    2: { intro H; vm_compute in H; discriminate. }
    reflexivity.
  - rewrite decide_True by (vm_compute; reflexivity).
    reflexivity.
Qed.


Lemma scalar_exact_board_pmm_disabled_lookup_transfer entry s eff :
  (forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r entry = ST.register_lookup r s) ->
  scalar_pmm_disabled s eff -> scalar_pmm_disabled entry eff.
Proof.
  intros Hlookup Hpmm. destruct eff; unfold scalar_pmm_disabled in *.
  - assert (Hreg : ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) entry =
        ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s).
    { apply Hlookup; try discriminate; reflexivity. }
    rewrite Hreg. exact Hpmm.
  - assert (Hreg : ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) entry =
        ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s).
    { apply Hlookup; try discriminate; reflexivity. }
    rewrite Hreg. exact Hpmm.
  - assert (Hreg : ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) entry =
        ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s).
    { apply Hlookup; try discriminate; reflexivity. }
    rewrite Hreg. exact Hpmm.
Qed.

Theorem scalar_exact_board_source_rvc_fp_aligned_clint_store_success_step
    `{FloatOps} initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_aligned_clint_store_success_case sys h ->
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
  destruct Hcase as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
    & pa & native & walk & tlb_data & Hfetch & Hfetch_bus & Hdecode16 & Halign & Hplan
    & Htranslation & Hwalk & Hwindow & Hnative & Hsingle_case & Hallow).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_compressed_fetch_match_known_schedule
    sys h s fetch_txns half tlb ic (sys_ram sys) Hexact Hpaging Hsatp Hlegal
    Hcoherent Haligned Hfetch Hfetch_bus) as (_ & fetched & t_fetch & _ & Hmatching).
  destruct (scalar_exact_board_fetched_rvc_fp_store_decode sys h s _ _ tlb fetched t_fetch
    half rs src imm Hexact Hmatching Hfp Hdecode16) as (HC & compressed & Hdecode & Hexecute).
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_freg h src).
  set (txn := scalar_source_device_store_txn pa W8 value).
  set (post := if decide (pa = scalar_board_msip0_write_pa)
    then scalar_source_write_msip0 sys value
    else if decide (pa = scalar_board_mtimecmp0_write_pa)
      then scalar_source_write_mtimecmp0 sys value
      else scalar_source_write_mtime sys value).
  set (data_txns := walk ++ [txn]).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (Hroute_address := scalar_clint_native_store_route_from_register pa W8 native Hwindow Hnative).
  destruct Hroute_address as [[Hw8 Hroute_address]|[Hw8 Hroute_address]]; [discriminate|].
  assert (Hroute : pa = scalar_board_msip0_write_pa \/
      exists timer, pa = scalar_board_clint_timer_address timer) by exact Hroute_address.
  assert (Hpa3 : pa = scalar_board_msip0_write_pa \/
      pa = scalar_board_mtimecmp0_write_pa \/ pa = scalar_board_mtime_write_pa).
  { destruct Hroute as [Hmsip|[timer Htimer]].
    - now left.
    - destruct timer; cbn [scalar_board_clint_timer_address] in Htimer.
      + right; right; exact Htimer.
      + right; left. unfold scalar_board_mtimecmp0_write_pa. exact Htimer. }
  assert (Hpa_bounds : bv_unsigned pa < 0x020C0000 /\
      0x02000000 < bv_unsigned pa + 8).
  { unfold scalar_clint_window in Hwindow. split; lia. }
  assert (Hwidth : scalar_fp_access_width Fp64 = W8) by reflexivity.
  assert (Hcallback : forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_sail_board_devices sys entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    (forall r, r <> sail_tlb_reg ->
      ST.register_beq r sail_nextpc_reg = false ->
      ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_beq r r_mip = false ->
      ST.register_lookup r entry = ST.register_lookup r s) ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs (hart_priv h) [] tlb va W8
        (word_to_le_bytes W8 value) data_txns (StoreOk [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys post /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys) Sail.RETIRE_SUCCESS
        (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram post)) tr /\
      R_hart (set_icache (set_tlb h tlb_data) ic) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      R_sail_board_devices post body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp ->
        r <> r_mtime -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_meip -> r <> ST.R_bitvector_1 ST.sig_seip ->
        r <> ST.R_bitvector_1 ST.sig_ssip ->
        ST.register_lookup r body = ST.register_lookup r entry)).
  { intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hlookup.
    destruct Hdevices as [Hclint Hsignals].
    pose proof (scalar_exact_board_pmm_disabled_lookup_transfer entry s eff Hlookup
      Heffective_pmm) as Hpmm_entry.
    destruct (scalar_exact_board_translated_aligned_fp_clint_store_route_with_entry_frame
      postfetch sys Fp64 imm rs src pa native walk tlb_data entry
      Halign (proj1 Hpa_bounds) (proj2 Hpa_bounds) Htranslation Hwalk Hsingle Hallow Hnative
      Hentry Hclint Hcache Hpaging Hsatp Hstatus HS Hpmm_entry Hcontrols Hhartid Hlegal)
      as (translated & hout & sys' & ttrans & tr & Hptw & Hexec & Hwritten_hart
        & Hwritten_cache & Hstore & Hroute_bus & Heffect & Hmmio & Hwritten_clint
        & Hsys & Hdevice_frame & Htranslated_frame).
    assert (Hcommit : sys' = post).
    { unfold txn in Heffect.
      exact (scalar_exact_board_timer_effect_w8_commit_at_address sys pa value sys'
        Heffect Hpa3). }
    subst sys'.
    assert (Hbody_devices : R_sail_board_devices post hout).
    { constructor.
      - exact Hwritten_clint.
      - assert (Hsig_post : sys_sig post = sys_sig sys).
        { unfold post. destruct (decide (pa = scalar_board_msip0_write_pa));
            [|destruct (decide (pa = scalar_board_mtimecmp0_write_pa))];
            unfold scalar_source_write_msip0, scalar_source_write_mtimecmp0,
              scalar_source_write_mtime; reflexivity. }
        rewrite Hsig_post.
        unfold R_sail_sig in *.
        assert (Hsig_frame : forall r,
          r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
          ST.register_lookup r hout = ST.register_lookup r entry).
        { intros r Htlb Hmsip Hcmp Htime.
          transitivity (ST.register_lookup r translated).
          - apply Hdevice_frame; assumption.
          - apply Htranslated_frame; assumption. }
        now rewrite !Hsig_frame by discriminate. }
    change (R_hart (set_icache (set_tlb h tlb_data) ic) hout) in Hwritten_hart.
    assert (Hrelated : R_hart (set_icache (set_tlb h tlb_data) ic) hout) by exact Hwritten_hart.
    assert (Hframe : forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp ->
        r <> r_mtime -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_meip -> r <> ST.R_bitvector_1 ST.sig_seip ->
        r <> ST.R_bitvector_1 ST.sig_ssip ->
        ST.register_lookup r hout = ST.register_lookup r entry).
    { intros r Htlb Hmsip Hcmp Htime _ _ _ _.
      transitivity (ST.register_lookup r translated).
      - apply Hdevice_frame; assumption.
      - apply Htranslated_frame; assumption. }
    exists hout, tr.
    split; [exact Hstore|].
    split; [exact Hroute_bus|].
    split.
    - unfold board_memory.
      assert (Hram_post : sys_ram post = sys_ram sys).
      { unfold post. destruct (decide (pa = scalar_board_msip0_write_pa));
          [|destruct (decide (pa = scalar_board_mtimecmp0_write_pa))]; reflexivity. }
      rewrite Hram_post. exact Hexec.
    - split; [exact Hrelated|].
      split; [exact Hwritten_cache|].
      split; [exact Hbody_devices|].
      exact Hframe. }
  destruct (scalar_exact_board_observed_rvc_fp_store_from_routed_success
    sys h s (input_step_no i) half rs src imm compressed post data_txns
    tlb ic tlb_data fetch_txns fetched t_fetch waiting final final_mem trace
    Hdecode16 HC Hdecode Hexecute Hfp Hexact Hwait Hnone Hmatching
    ltac:(unfold post; destruct (decide (pa = scalar_board_msip0_write_pa));
      [unfold scalar_source_write_msip0|destruct (decide (pa = scalar_board_mtimecmp0_write_pa));
        [unfold scalar_source_write_mtimecmp0|unfold scalar_source_write_mtime]]; reflexivity)
    ltac:(unfold post; destruct (decide (pa = scalar_board_msip0_write_pa));
      [unfold scalar_source_write_msip0|destruct (decide (pa = scalar_board_mtimecmp0_write_pa));
        [unfold scalar_source_write_mtimecmp0|unfold scalar_source_write_mtime]]; reflexivity)
    ltac:(intros entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hlookup;
      assert (Hpmm_entry : scalar_pmm_disabled entry eff);
      [eapply scalar_board_controls_frame_pmm; [|exact Heffective_pmm];
        intros r Hin; unfold scalar_board_control_registers in Hin;
        repeat destruct Hin as [<-|Hin]; try contradiction;
        apply Hlookup; reflexivity || discriminate|];
      destruct (Hcallback entry Hentry Hcache Hcontrols Hdevices HS Hhartid Hlookup)
        as (body & tr & Hstore & Hroute_bus & Hexec & Hrelated & Hbody_cache & Hbody_devices & Hframe);
      exists body, tr;
      exact (conj Hstore
        (conj Hroute_bus
          (conj Hexec
            (conj Hrelated
              (conj Hbody_cache
                (conj Hbody_devices Hframe)))))))
    Hfixed) as (Hsource & Hwaiting & Hmemory & Houtcome & Hclock & Hnext & Hcontrols).
  set (retired := retire_to (set_icache (set_tlb h tlb_data) ic) (bv_add_Z (hart_pc h) 2)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired post (sys_ram post))) in *.
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)).
  split.
  - unfold ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.board_memory.
    assert (Hmem_frame :
      {| sail_boot_rom := sys_rom sys_final; sail_main_ram := sys_ram sys_final |} =
      {| sail_boot_rom := sys_rom sys; sail_main_ram := sys_ram post |}).
    { unfold sys_final, scalar_source_board_tick, scalar_source_board, post.
      destruct (decide (pa = scalar_board_msip0_write_pa));
        [reflexivity|destruct (decide (pa = scalar_board_mtimecmp0_write_pa)); reflexivity]. }
    exact (eq_trans Hmemory (eq_sym Hmem_frame)).
  - split.
    { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
      split.
      - destruct Hclock as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (scalar_exact_board_silent_steps_reachable _ _ Hpath).
      - split.
        + assert (Hfinal_ram : sys_ram sys_final = sys_ram sys).
          { unfold sys_final, scalar_source_board_tick, scalar_source_board, post.
            destruct (decide (pa = scalar_board_msip0_write_pa));
              [reflexivity|destruct (decide (pa = scalar_board_mtimecmp0_write_pa)); reflexivity]. }
          assert (Hretired_ic : hart_icache retired = ic) by (unfold retired; reflexivity).
          rewrite Hfinal_ram, Hretired_ic.
          destruct Hmatching as (Hsource_fetch & Hfetch_bus_match & _).
          exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
            (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
            ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus_match)).
        + exact Hnext. }
    { split.
      - split; [right; now exists post|].
        destruct Hclock as [[Hpath _ _] _].
        exact Hpath.
      - rewrite Hexit.
        change (sail_macro_observes_hart_outcome handle (input_step_no i) false s
          (board_memory sys) waiting trace HRetired).
        exact Houtcome. }
Qed.

Theorem scalar_exact_board_source_rvc_fp_aligned_clint_store_success_matcher
    initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    (@scalar_exact_board_source_rvc_fp_aligned_clint_store_success_input
      SailFloatOps initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary
    (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_aligned_clint_store_success_step
    initial_ram disk sectors i sys h s waiting final final_mem trace
    Hboundary Hexit Htick (Hadmit sys h eq_refl Hboundary) Hrun).
Qed.
