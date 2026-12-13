(** * Reflect an observed retired FLW or FLD at the exact board boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardTranslationProfile
  ScalarAccessBoardExactPmaFpSplitLoadAgreement ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessFpLoadExecution ScalarAccessFpLoadDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaSplitLoadErrorOrigin PrivEquiv_MretSretMacro ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty TryStepSuccess
  ScalarAccessBoardBoundary ScalarAccessBoardPostlude XRegBridge LrScEquiv SigEquiv IrqEquivSourceMipBridge ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
Import ListNotations.

Local Ltac fp_load_fixed_register rd :=
  first [reflexivity |
    let Hr := fresh "Hfreg" in
    pose proof (sail_freg_num_range rd) as Hr;
    cbn [ST.register_beq ST.register_bitvector_64_beq];
    apply Z.eqb_neq;
    cbn [ST.num_of_register_bitvector_64] in *; lia].

Theorem scalar_exact_board_observed_fp_split_load_reflects `{FloatOps}
    sys h s step_no raw fmt first
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let w := scalar_fp_access_width fmt in
  let rs := bv_extract 15 5 raw in
  let rd := bv_extract 7 5 raw in
  let imm := bv_extract 20 12 raw in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 7 raw = Z_to_bv 7 0x07 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  (forall entry, R_hart (set_icache (set_tlb h tlb1) ic1) entry ->
    scalar_exact_board_split_load_ram_permissions
      (set_icache (set_tlb h tlb1) ic1) entry rom ram va w first) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\ waiting = false /\ final_mem = mem /\
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\ hart_icache retired = ic1.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff w rs rd imm va Hopcode Hwidth Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hbounds Hsplit Htranslated Hpermissions Hrun Hobserved.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof Hboundary as Hboundary_initial.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch
    & Hfetched & Hfetched_cache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  rewrite (scalar_decode_raw_fp_load raw fmt Hopcode Hwidth) in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (t_irq & Hirq).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
    rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as (Hcycle & Hretire).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry_hart & Hlanding & Hpostfetch & Hnext & Hentry_data_frame).
  destruct (scalar_counter_gates_after_fetch_data cs s_irq entry
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Hentry_data_frame)
    as (Hentry_cycle & Hentry_retire).
  assert (Hfetched_misa : ST.register_lookup SailPostlude.sail_misa_reg fetched =
    ST.register_lookup SailPostlude.sail_misa_reg s).
  { rewrite Hfetch_frame by discriminate.
    rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
  { rewrite Hfetched_misa.
    change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa_reg. reflexivity. }
  pose proof (R_hart_frame_tlb _ _ _ (R_hart_sample_retirement h s_irq Hirq_rel) Hfetch_frame)
    as Hfetched_hart.
  destruct (scalar_sail_decode_fp_load_on_board board mem h fetched raw fmt Hfetched_hart
    Hfp HF (fun _ => HD) Hopcode Hwidth) as (t_decode & Hdecode).
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  destruct (scalar_exact_board_fp_split_load_macro_agrees h irqs mtime fetch_txns tlb1 ic1
    s s_irq fetched rom ram step_no false fmt rs rd imm raw false first t_update t_irq [] t_fetch
    t_decode waiting final final_mem trace Hwait (R_hart_active h s Hrel Hwait) Hirq_active
    Hupdate Hirq Hreenter Hsail_fetch Hdecode Hlanding Hpostfetch Hentry_cache Hpaging Hsatp
    Hstatus Hentry_pmm Hentry_controls Hlegal Hbounds Hsplit Htranslated (Hpermissions entry Hpostfetch) Hnone Hfp Hempty Hsource_fetch
    Hfetch_bus Hnext Hentry_cycle Hentry_retire Hrun)
    as [(body & t_active & data_txns & tlb & value & translated & _ & _ & _ & _ & Hsource
      & Hrelated & Hwaiting' & Hfinal & Hmem & _ & Hclock_cache & Hsafe_data
      & Htranslated_cache & Hwritten & Hframe) | Herror].
  - set (retired := retire_to (write_freg (set_icache (set_tlb h tlb) ic1) rd value)
      (bv_add_Z (hart_pc h) 4)) in *.
    set (sys_final := scalar_source_board_tick (scalar_source_board retired sys ram)).
    assert (Hwb : forall r,
      ST.register_beq r fp_mstatus_reg = false ->
      ST.register_beq r (ST.R_bitvector_64 (sail_freg rd)) = false ->
      ST.register_lookup r body = ST.register_lookup r translated).
    { intros r Hms Hfpreg. rewrite Hwritten. now apply scalar_fp_write_lookup_other. }
    assert (Hbody_cache : R_scalar_direct_translation_cache (hart_tlb retired) body).
    { change (hart_tlb retired) with tlb.
      apply (scalar_direct_cache_lookup_frame tlb translated); [|exact Htranslated_cache].
      apply Hwb; reflexivity. }
    assert (Hfinal_controls : scalar_board_controls_preserved s final).
    { intros r Hin. rewrite Hfinal, (scalar_board_controls_through_clock _ r Hin).
      pose proof (scalar_board_controls_through_translation s fetched translated Hfetch_frame Hframe)
        as Hdata_controls.
      specialize (Hdata_controls r Hin).
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        rewrite Hwb by fp_load_fixed_register rd; exact Hdata_controls. }
    assert (Hdevices : R_sail_board_devices sys_final final).
    { rewrite Hfinal. apply (scalar_successful_postlude_ticks_board_devices sys).
      destruct (scalar_fetch_data_preserves_board_devices sys s fetched translated
        Hfetch_frame Hframe Hdev) as [[Hmsip Hcmp Htime] Hsignals].
      constructor.
      - constructor; rewrite Hwb by fp_load_fixed_register rd; assumption.
      - unfold R_sail_sig in *. now rewrite !Hwb by fp_load_fixed_register rd. }
    assert (Hfinal_mip : scalar_mip_software_frame (hart_csr retired) final).
    { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
        [reflexivity|reflexivity| |exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)].
      unfold sail_mip_raw, r_mip. rewrite Hfinal, tick_clock_lookup_other,
        successful_try_step_state_lookup_other by reflexivity.
      rewrite Hwb by fp_load_fixed_register rd.
      unfold entry, put_sail_nextpc in Hframe.
      rewrite Hframe, register_lookup_set_other, Hfetch_frame,
        sample_retirement_lookup_other by (reflexivity || discriminate).
      reflexivity. }
    assert (Hreservation_final : R_sail_reservation (hart_reservation retired) final).
    { unfold R_sail_reservation in *. change (hart_reservation retired) with (hart_reservation h).
      rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hwb by reflexivity.
      now rewrite (scalar_board_data_register_frame s fetched translated sail_reservation_addr_reg
        Hfetch_frame Hframe) by (reflexivity || discriminate). }
    assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
    { rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hwb by fp_load_fixed_register rd.
      now rewrite (scalar_board_data_register_frame s fetched translated (ST.R_bitvector_64 ST.mhartid)
        Hfetch_frame Hframe) by (reflexivity || discriminate). }
    assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ data_txns)).
    { apply Forall_app. exact (conj Hsafe_fetch Hsafe_data). }
    exists data_txns, retired. split; [exact Hsource|]. split; [exact Hrelated|].
    split; [exact Hwaiting'|]. split; [exact Hmem|].
    rewrite Hwaiting', Hmem in Hrun.
    pose proof (scalar_exact_board_ram_retirement_finish sys h s step_no retired fetch_txns data_txns
      ram final trace Hboundary_initial Hwait Hsafe Hsource Hrelated (Hclock_cache _ Hbody_cache)
      Hfinal_mip Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun) as [Hclocked Hexact].
    exact (conj Hclocked (conj Hexact (conj Hfinal_controls eq_refl))).
  - destruct Herror as (observed & (fault_regs, fault_mem) & t_active & error &
      executed & t_exec & Hactive & Herror & Hexit).
    destruct (scalar_exact_board_split_load_error_is_trap
      (set_icache (set_tlb h tlb1) ic1) entry rom ram rs imm w first error executed t_exec
      Hpostfetch Hpaging Hsatp Hstatus Hentry_pmm Htranslated Hbounds Hsplit Herror)
      as (fault_priv & context & fault_pc & ->).
    destruct Hexit as [-> _].
    assert (Hfault : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome context)).
    { eapply sail_scalar_macro_observes_active;
        [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity]. }
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserved Hfault)
      as Himpossible.
    discriminate Himpossible.
Qed.
