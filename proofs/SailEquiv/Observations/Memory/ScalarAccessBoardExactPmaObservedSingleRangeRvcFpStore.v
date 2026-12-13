(** * Reflect an observed retired single-range compressed floating-point store at the exact board boundary *)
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
  ScalarAccessBoardExactPmaFpSingleRangeRvcStoreAgreement ScalarAccessBoardExactPmaFpMisalignedStoreBody
  ScalarAccessFpLoadExecution ScalarAccessExecuteStore ScalarAccessFpLoadDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessAlignedLoadFrameMacro ScalarAccessCounterGates ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaStoreErrorOrigin PrivEquiv_MretSretMacro ScalarAccessMacroObservation ActiveOpImm RamChunks BoundaryOutcomeAgreement SeqMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardCachePostlude IrqEquivUpdateFull MemComposition ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import JumpAlignment ScalarAccessRvcStackWordMemoryDecode
  ScalarAccessRvcStackDoublewordMemoryDecode ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessRvcFpDoublewordStoreDecode ScalarAccessFpStoreExecution ScalarAccessFetchDataFrame SigEquiv IrqEquivSourceMipBridge
  ScalarAccessRvcFpQuadrantZeroStoreDecode RvcEquiv_MoreOps Bitfield.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaLoadBoardFinish ScalarAccessBoardSoftwareMip
  ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRetirementFinish
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundary ScalarAccessBoardPostlude
  ScalarAccessBoardSoftwareMip TryStepSuccess LrScEquiv ScalarAccessBoardScalarSetup.
Open Scope Z_scope.
Import ListNotations.

Theorem scalar_exact_board_observed_single_range_rvc_fp_store_reflects `{FloatOps}
    sys h s step_no half rs src (imm : bv 12) instruction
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
  let eff := effective_priv cs priv AccStore in
  let fmt := Fp64 in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  decode16 half = Some (I_FStore fmt rs src (sext64 imm)) ->
  (sail_misa_c_enabled fetched ->
    (exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_Zcd) fetched true fetched tr) ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched instruction fetched tr) ->
  Sail.execute instruction = ST.returnM (ST.ExecuteAs (scalar_sail_fp_store fmt imm rs src)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (is_aligned va w = true \/
   (is_aligned va w = false /\
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  (forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired (sail_main_ram final_mem) /\
    R_hart retired final /\ waiting = false /\ sail_boot_rom final_mem = rom /\
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys (sail_main_ram final_mem)) in
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\ hart_icache retired = ic1 /\
    exists pa walk tlb2,
      translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) /\
      bus_txns_step bus walk ram ram /\
      sail_main_ram final_mem = mem_write_bytes ram pa
        (word_to_le_bytes w (read_freg h src)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w va Hsrc Hdecoder Hlower Hfp Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hrange Hram_base Hrun Hobserved.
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
  rewrite Hsrc in Hsource_fetch.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hentry_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r entry = ST.register_lookup r s).
  { intros r Htlb Hpc Hinc Hreg. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other, Hfetch_frame by assumption.
    rewrite sample_retirement_lookup_other by exact Hinc.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hentry_frame : scalar_board_controls_preserved s entry).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hentry_lookup; reflexivity || discriminate. }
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
  destruct (scalar_fetch_data_hart_frame_at 2 h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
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
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched)
      = Z_to_bv 1 1). rewrite Hfetched_misa.
    change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  pose proof (scalar_sail_fp_load_width_guard_runs reject_effects h fetched Fp64
    Hfetched_hart Hfp HF (fun _ => HD)) as Hzcd_d.
  pose proof (Hdecoder HC (sail_zcd_enabled_runs reject_effects fetched HC Hzcd_d)) as Hdecode.
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hentry_pmm.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  destruct (scalar_exact_board_fp_single_range_rvc_store_macro_agrees h irqs mtime fetch_txns tlb1 ic1
    s s_irq fetched rom ram step_no false fmt rs src imm half instruction false t_update t_irq [] t_fetch
    waiting final final_mem trace Hwait (R_hart_active h s Hrel Hwait) Hirq_active
    Hupdate Hirq Hreenter Hsail_fetch HC Hdecode Hlower Hlanding Hpostfetch Hentry_cache Hpaging Hsatp
    Hstatus Hentry_pmm Hentry_controls Hlegal Hrange Hram_base Hnone Hfp Hempty Hsource_fetch
    Hfetch_bus Hnext Hentry_cycle Hentry_retire Hrun)
    as [(body & body_mem & t_active & data_txns & tlb & _ & Hdata & Hsource & Hrelated
      & Hwaiting' & Hfinal & Hmem & _ & Hcache & Hsafe_data & Hframe) | Herror].
  - set (retired := retire_to (set_icache (set_tlb h tlb) ic1) (bv_add_Z (hart_pc h) 2)) in *.
    pose proof Hdata as (pa & translated & tlb' & walk & Htranslation & Hwalk & _ & _ & _ & Hbody & _).
    injection Hbody as _ Hram.
    rewrite Hram in Hmem.
    assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
      ST.register_beq r sail_nextpc_reg = false ->
      ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_beq r r_mip = false ->
      ST.register_lookup r body = ST.register_lookup r s).
    { intros r Htlb Hpc Hinc Hreg. rewrite Hframe by exact Htlb.
      now apply Hentry_lookup. }
    assert (Hfinal_controls : scalar_board_controls_preserved s final).
    { intros r Hin. rewrite Hfinal, (scalar_board_controls_through_clock _ r Hin).
      unfold scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction;
        apply Hbody_lookup; reflexivity || discriminate. }
    set (after_ram := sail_main_ram final_mem).
    set (sys_final := scalar_source_board_tick (scalar_source_board retired sys after_ram)).
    assert (Hdevices : R_sail_board_devices sys_final final).
    { rewrite Hfinal. apply (scalar_successful_postlude_ticks_board_devices sys).
      destruct Hdev as [[Hmsip Hcmp Htime] Hsignals].
      constructor.
      - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
      - unfold R_sail_sig in *.
        now rewrite !Hbody_lookup by (reflexivity || discriminate). }
    assert (Hfinal_mip : scalar_mip_software_frame (hart_csr retired) final).
    { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
        [reflexivity|reflexivity| |exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)].
      unfold sail_mip_raw, r_mip. rewrite Hfinal, tick_clock_lookup_other,
        successful_try_step_state_lookup_other by reflexivity.
      unfold entry, put_sail_nextpc in Hframe.
      rewrite Hframe, register_lookup_set_other, Hfetch_frame,
        sample_retirement_lookup_other by (reflexivity || discriminate).
      reflexivity. }
    assert (Hreservation_final : R_sail_reservation (hart_reservation retired) final).
    { unfold R_sail_reservation in *. change (hart_reservation retired) with (hart_reservation h).
      rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      now rewrite Hbody_lookup by (reflexivity || discriminate). }
    assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
    { rewrite Hfinal, tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      now rewrite Hbody_lookup by (reflexivity || discriminate). }
    assert (Hsafe : Forall scalar_ram_load_store_success (fetch_txns ++ data_txns)).
    { apply Forall_app. exact (conj Hsafe_fetch Hsafe_data). }
    assert (Hrom : sail_boot_rom final_mem = rom) by now rewrite Hmem.
    assert (Hphysical : final_mem = mkSailPhysicalMemory rom after_ram).
    { unfold after_ram. now rewrite Hmem. }
    rewrite Hram, <- Hmem in Hsource.
    exists data_txns, retired. split; [exact Hsource|].
    split; [exact Hrelated|]. split; [exact Hwaiting'|]. split; [exact Hrom|].
    rewrite Hwaiting', Hphysical in Hrun.
    pose proof (scalar_exact_board_ram_retirement_finish sys h s step_no retired fetch_txns data_txns
      after_ram final trace Hboundary_initial Hwait Hsafe Hsource Hrelated Hcache Hfinal_mip
      Hfinal_controls Hdevices Hreservation_final Hmhartid_final Hrun) as [Hclocked Hexact].
    split; [exact Hclocked|]. split; [exact Hexact|]. split; [exact Hfinal_controls|].
    split; [reflexivity|]. exists pa, walk, tlb'. split; [exact Htranslation|].
    split; [exact Hwalk|unfold after_ram; now rewrite Hmem].
  - destruct Herror as (observed & (fault_regs, fault_mem) & t_active & error &
      executed & t_exec & Hactive & Herror & Hexit).
    destruct (scalar_exact_board_store_virtual_error_is_trap 0x80000000
      (set_icache (set_tlb h tlb1) ic1) entry mem rs imm w
      (scalar_store_payload w (read_freg h src)) error executed t_exec
      Hpostfetch Hpaging Hsatp Hstatus Hentry_pmm Herror)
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

Theorem scalar_exact_board_observed_single_range_fsdsp_reflects `{FloatOps}
    sys h s step_no half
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
  let eff := effective_priv cs priv AccStore in
  let fmt := Fp64 in
  let w := scalar_fp_access_width fmt in
  let rs := rvc_x2 in
  let src := bv_extract 2 5 half in
  let imm := bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (is_aligned va w = true \/
   (is_aligned va w = false /\
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  (forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired (sail_main_ram final_mem) /\
    R_hart retired final /\ waiting = false /\ sail_boot_rom final_mem = rom /\
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys (sail_main_ram final_mem)) in
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\ hart_icache retired = ic1 /\
    exists pa walk tlb2,
      translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) /\
      bus_txns_step bus walk ram ram /\
      sail_main_ram final_mem = mem_write_bytes ram pa
        (word_to_le_bytes w (read_freg h src)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w rs src imm va
    Hq Hf.
  eapply (scalar_exact_board_observed_single_range_rvc_fp_store_reflects
    sys h s step_no half rs src imm (sail_rvc_fsdsp_instruction half)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace).
  - unfold rs, src, imm, fmt.
    rewrite rvc_stack_doubleword_memory_sign_extended_offset.
    exact (source_rvc_fsdsp_decode half Hq Hf).
  - intros HC Hzcd. exact (sail_decode_rvc_fsdsp_runs_with_guard reject_effects
      fetched half HC Hzcd Hq Hf).
  - rewrite sail_rvc_fsdsp_execute_as, sail_rvc_fsdsp_redirect_fp64. reflexivity.
Qed.

Definition rvc_fsd_source_offset (half : word16) : bv 8 :=
  bv_concat 8 (bv_extract 5 2 half)
    (bv_concat 6 (bv_extract 10 3 half) (Z_to_bv 3 0)).

Lemma rvc_fsd_offset_sign_extended half :
  sext64 (bv_zero_extend 12 (rvc_fsd_source_offset half)) =
  zext64 (rvc_fsd_source_offset half).
Proof.
  pose proof (bv_unsigned_in_range 8 (rvc_fsd_source_offset half)) as Hoff.
  change (0 <= bv_unsigned (rvc_fsd_source_offset half) < 256) in Hoff.
  apply bv_eq. unfold sext64, zext64.
  rewrite bv_sign_extend_unsigned, bv_zero_extend_signed.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_swrap_small by (change
    (-2048 <= bv_unsigned (rvc_fsd_source_offset half) < 2048); lia).
  apply bv_wrap_small.
  change (0 <= bv_unsigned (rvc_fsd_source_offset half) < 18446744073709551616).
  lia.
Qed.

Lemma rvc_fsd_offset_concat half :
  rvc_fsd_source_offset half = @concat_vec 5 3
    (rvc_fp_quadrant_zero_store_uimm half) ('b"000").
Proof.
  unfold rvc_fsd_source_offset, rvc_fp_quadrant_zero_store_uimm, concat_vec.
  apply bv_eq.
  change (bv_unsigned (bv_concat (2 + 6) (bv_extract 5 2 half)
      (bv_concat (3 + 3) (bv_extract 10 3 half) (Z_to_bv 3 0))) =
    bv_unsigned (bv_concat (5 + 3)
      (bv_concat (2 + 3) (bv_extract 5 2 half) (bv_extract 10 3 half)) (Z_to_bv 3 0))).
  rewrite !concat_unsigned_add. cbn. lia.
Qed.

Local Lemma sail_cfreg2rvc_reg (r : bv 3) :
  Sail.cfregidx_to_fregidx (Sail.encdec_cfreg_backwards r) = ST.Fregidx (rvc_reg r).
Proof.
  pose proof (bv_unsigned_in_range 3 r) as Hr.
  change (0 <= bv_unsigned r < 8) in Hr.
  assert (Hv : bv_unsigned r = 0 \/ bv_unsigned r = 1 \/ bv_unsigned r = 2 \/
    bv_unsigned r = 3 \/ bv_unsigned r = 4 \/ bv_unsigned r = 5 \/
    bv_unsigned r = 6 \/ bv_unsigned r = 7) by lia.
  destruct Hv as [Hv|[Hv|[Hv|[Hv|[Hv|[Hv|[Hv|Hv]]]]]]];
    let digit := lazymatch type of Hv with _ = ?digit => digit end in
    replace r with (Z_to_bv 3 digit) by (apply bv_eq; symmetry; exact Hv);
    reflexivity.
Qed.

Theorem scalar_exact_board_observed_single_range_fsd_reflects `{FloatOps}
    sys h s step_no half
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
  let eff := effective_priv cs priv AccStore in
  let fmt := Fp64 in
  let w := scalar_fp_access_width fmt in
  let rs := rvc_reg (bv_extract 7 3 half) in
  let src := rvc_reg (bv_extract 2 3 half) in
  let imm := bv_zero_extend 12 (rvc_fsd_source_offset half) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 2 half = Z_to_bv 2 0 ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (is_aligned va w = true \/
   (is_aligned va w = false /\
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  (forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired (sail_main_ram final_mem) /\
    R_hart retired final /\ waiting = false /\ sail_boot_rom final_mem = rom /\
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys (sail_main_ram final_mem)) in
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\ hart_icache retired = ic1 /\
    exists pa walk tlb2,
      translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) /\
      bus_txns_step bus walk ram ram /\
      sail_main_ram final_mem = mem_write_bytes ram pa
        (word_to_le_bytes w (read_freg h src)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w rs src imm va
    Hq Hf.
  eapply (scalar_exact_board_observed_single_range_rvc_fp_store_reflects
    sys h s step_no half rs src imm (sail_rvc_fsd_instruction half)
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace).
  - unfold rs, src, imm, fmt.
    rewrite rvc_fsd_offset_sign_extended.
    exact (source_rvc_fsd_decode half Hq Hf).
  - intros HC Hzcd. exact (sail_decode_rvc_fsd_runs_with_guard reject_effects
      fetched half HC Hzcd Hq Hf).
  - rewrite sail_rvc_fsd_execute_as, sail_rvc_fsd_redirect_fp64.
    unfold imm, rs, src, scalar_sail_fp_store.
    rewrite rvc_fsd_offset_concat, sail_creg2reg_rvc_reg, sail_cfreg2rvc_reg.
    reflexivity.
Qed.


Definition rvc_fp_store_base (stack : bool) (half : word16) : reg_id :=
  if stack then rvc_x2 else rvc_reg (bv_extract 7 3 half).

Definition rvc_fp_store_source (stack : bool) (half : word16) : reg_id :=
  if stack then bv_extract 2 5 half else rvc_reg (bv_extract 2 3 half).

Definition rvc_fp_store_immediate (stack : bool) (half : word16) : bv 12 :=
  if stack then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
  else bv_zero_extend 12 (rvc_fsd_source_offset half).

Lemma rvc_fp_store_decode_execute_by_quadrant (stack : bool) (half : word16) fetched :
  bv_extract 0 2 half = Z_to_bv 2 (if stack then 2 else 0) ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  decode16 half = Some (I_FStore Fp64 (rvc_fp_store_base stack half)
    (rvc_fp_store_source stack half) (sext64 (rvc_fp_store_immediate stack half))) /\
  (sail_misa_c_enabled fetched ->
    (exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_Zcd) fetched true fetched tr) ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched
      (if stack then sail_rvc_fsdsp_instruction half else sail_rvc_fsd_instruction half)
      fetched tr) /\
  Sail.execute (if stack then sail_rvc_fsdsp_instruction half else sail_rvc_fsd_instruction half) =
    ST.returnM (ST.ExecuteAs (scalar_sail_fp_store Fp64 (rvc_fp_store_immediate stack half)
      (rvc_fp_store_base stack half) (rvc_fp_store_source stack half))).
Proof.
  intros Hq Hf. destruct stack.
  - split.
    + unfold rvc_fp_store_base, rvc_fp_store_source, rvc_fp_store_immediate.
      rewrite rvc_stack_doubleword_memory_sign_extended_offset.
      exact (source_rvc_fsdsp_decode half Hq Hf).
    + split.
      * intros HC Hzcd. exact (sail_decode_rvc_fsdsp_runs_with_guard reject_effects
          fetched half HC Hzcd Hq Hf).
      * rewrite sail_rvc_fsdsp_execute_as, sail_rvc_fsdsp_redirect_fp64. reflexivity.
  - split.
    + unfold rvc_fp_store_base, rvc_fp_store_source, rvc_fp_store_immediate.
      rewrite rvc_fsd_offset_sign_extended. exact (source_rvc_fsd_decode half Hq Hf).
    + split.
      * intros HC Hzcd. exact (sail_decode_rvc_fsd_runs_with_guard reject_effects
          fetched half HC Hzcd Hq Hf).
      * rewrite sail_rvc_fsd_execute_as, sail_rvc_fsd_redirect_fp64.
        unfold rvc_fp_store_immediate, rvc_fp_store_base, rvc_fp_store_source,
          scalar_sail_fp_store.
        rewrite rvc_fsd_offset_concat, sail_creg2reg_rvc_reg, sail_cfreg2rvc_reg.
        reflexivity.
Qed.

Theorem scalar_exact_board_observed_single_range_rvc_fp_store_by_quadrant `{FloatOps} (stack : bool)
    sys h s step_no half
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
  let eff := effective_priv cs priv AccStore in
  let fmt := Fp64 in
  let w := scalar_fp_access_width fmt in
  let rs := rvc_fp_store_base stack half in
  let src := rvc_fp_store_source stack half in
  let imm := rvc_fp_store_immediate stack half in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 2 half = Z_to_bv 2 (if stack then 2 else 0) ->
  bv_extract 13 3 half = Z_to_bv 3 5 ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  (is_aligned va w = true \/
   (is_aligned va w = false /\
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  (forall pa walk tlb2,
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  exists data_txns retired,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired (sail_main_ram final_mem) /\
    R_hart retired final /\ waiting = false /\ sail_boot_rom final_mem = rom /\
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys (sail_main_ram final_mem)) in
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final /\ hart_icache retired = ic1 /\
    exists pa walk tlb2,
      translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) /\
      bus_txns_step bus walk ram ram /\
      sail_main_ram final_mem = mem_write_bytes ram pa
        (word_to_le_bytes w (read_freg h src)).
Proof.
  destruct stack.
  - apply scalar_exact_board_observed_single_range_fsdsp_reflects.
  - apply scalar_exact_board_observed_single_range_fsd_reflects.
Qed.
