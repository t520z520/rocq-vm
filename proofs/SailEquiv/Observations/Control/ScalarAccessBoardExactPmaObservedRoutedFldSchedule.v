(** * Match a retired C.FLD using a checked memory provider *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaTranslatedRangePairLoadRound
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadBody
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedMmioProjection.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpTranslatedRoutedLoad ScalarAccessBoardExactPmaFpSplitLoadBody
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody ScalarMstatusModePreservation
  ScalarAccessPaging ScalarPagingProfilePreservation ScalarAccessDirectTranslationCache SatpModePreservation Sv39EquivPmpScan
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpDoublewordMemoryDecode
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessBoardExactPmaRetiredCompressedFetch.
From SailStdpp Require Import MachineWord.
From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveRvc
  ScalarAccessRvcFpQuadrantZeroLoadDecode ScalarAccessFpLoadDecode JumpAlignment Bitfield.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma rvc_fld_offset_agrees half :
  zext64 (bv_concat 8 (bv_extract 5 2 half)
    (bv_concat 6 (bv_extract 10 3 half) (Z_to_bv 3 0))) =
  sext64 (bv_zero_extend 12
    (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0))).
Proof.
  assert (Hoffset : @concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0) =
      bv_concat 8 (bv_extract 5 2 half)
        (bv_concat 6 (bv_extract 10 3 half) (Z_to_bv 3 0))).
  { unfold rvc_fp_doubleword_uimm, concat_vec. apply bv_eq.
    change (bv_unsigned (bv_concat (5 + 3)
      (bv_concat (2 + 3) (bv_extract 5 2 half) (bv_extract 10 3 half)) (Z_to_bv 3 0)) =
      bv_unsigned (bv_concat (2 + 6) (bv_extract 5 2 half)
        (bv_concat (3 + 3) (bv_extract 10 3 half) (Z_to_bv 3 0)))).
    rewrite !concat_unsigned_add. cbn. lia. }
  rewrite Hoffset.
  set (off := bv_concat 8 (bv_extract 5 2 half) (bv_concat 6 (bv_extract 10 3 half) (Z_to_bv 3 0))).
  pose proof (bv_unsigned_in_range 8 off) as Hrange.
  change (0 <= bv_unsigned off < 256) in Hrange.
  symmetry. apply bv_eq. unfold sext64, zext64.
  rewrite bv_sign_extend_unsigned, bv_zero_extend_signed.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite bv_swrap_small by (change (-2048 <= bv_unsigned off < 2048); lia).
  apply bv_wrap_small.
  change (0 <= bv_unsigned off < 18446744073709551616). lia.
Qed.

Theorem scalar_exact_board_observed_routed_fld_reflects `{FloatOps}
    sys h s step_no half
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let fmt := Fp64 in
  let w := W8 in
  let rs := (rvc_reg (bv_extract 7 3 half)) in
  let rd := rvc_reg (bv_extract 2 3 half) in
  let imm := bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0)) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  bv_extract 0 2 half = Z_to_bv 2 0 ->
  bv_extract 13 3 half = Z_to_bv 3 1 ->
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
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb1) ic1)
    w imm rs tlb2 matches ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists bytes data devices,
  matches bytes data devices /\
  let value := scalar_fp_load_bytes_value fmt bytes in
  let txns := fetch_txns ++ data in
  let retired := retire_to (write_freg (set_icache (set_tlb h tlb2) ic1) rd
    value) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired sys /\
  board_mmio_trace board txns  = devices /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w rs rd imm va
    Hquadrant Hfunct3 Hfp Hboundary Hwait Hnone Hmatched.
  rewrite (source_rvc_fld_decode half Hquadrant Hfunct3), rvc_fld_offset_agrees in Hmatched.
  eapply (scalar_exact_board_observed_translated_routed_fp_load_reflects_at
    sys h s step_no (zext32 half) 2 (ST.F_RVC half) fmt imm rs rd
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace);
    try eassumption.
  intros sampled body t_irq t_exec Hfetched Hmisa Hlanding Hirq Hreenter Hfetch Hexec.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched)
      = Z_to_bv 1 1). rewrite Hmisa. apply bv_eq. reflexivity. }
  pose proof (scalar_sail_fp_load_width_guard_runs reject_effects h fetched Fp64
    Hfetched Hfp ltac:(rewrite Hmisa; reflexivity)
    ltac:(intros _; rewrite Hmisa; reflexivity)) as HD.
  destruct (sail_decode_rvc_fld_runs_with_guard reject_effects fetched half HC
    (sail_zcd_enabled_runs reject_effects fetched HC HD) Hquadrant Hfunct3) as [td Hdecode].
  assert (Hredirected : sail_run handle (Sail.execute (sail_rvc_fld_redirect half))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), mem)
    Sail.RETIRE_SUCCESS (body, mem) t_exec)
    by (rewrite sail_rvc_fld_redirect_fp64; exact Hexec).
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    (sail_rvc_fld_instruction half) (sail_rvc_fld_redirect half) _ body false
    t_irq [] t_fetch t_exec HC (ex_intro _ td Hdecode) (sail_rvc_fld_decode_executes_as half)
    Hirq Hreenter Hfetch Hlanding Hredirected) as (t_active & Hactive).
  do 2 eexists. exact Hactive.
Qed.

Definition scalar_exact_board_observed_routed_fld_success_input
    `{FloatOps} initial_ram disk sectors matches i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      let cs := hart_csr h in
      let initial := ST.HART_ACTIVE tt in
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      forall (half : word16), ST.instr_info_instbits info = bv_zero_extend 32 half ->
      bv_extract 0 2 half = Z_to_bv 2 0 /\
      bv_extract 13 3 half = Z_to_bv 3 1 /\
      fp_enabled cs = true /\
      (forall fetch_txns tlb ic fetched t_fetch,
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        scalar_source_single_hart sys ->
        hart_scalar_paging_profile h ->
        hart_satp_mode_legal h ->
        scalar_mstatus_mode_legal (csr_mstatus cs) ->
        sv39_pmp_addresses_legal (csr_pmp cs) ->
        exists tlb',
          scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb) ic)
            W8 (bv_zero_extend 12 (@concat_vec 5 3 (rvc_fp_doubleword_uimm half) (Z_to_bv 3 0)))
            (rvc_reg (bv_extract 7 3 half)) tlb' (fun _ _ devices => matches devices)).

Theorem scalar_exact_board_observed_routed_fld_success
    `{FloatOps} initial_ram disk sectors matches i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_routed_fld_success_input
    initial_ram disk sectors matches i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys obs h' sys /\
    matches (board_mmio_trace board (macro_bus_trace obs)) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & Htyped & Hcompressed & Hdecoded).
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
  destruct (Hdecoded half Hbits) as (Hquadrant & Hfunct3 & Hfp & Hprovider).
  destruct Hboundary as ((Hreach & Hcoherent & Hexact) & Hpmm_machine).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hexact) as Hsingle.
  destruct (Hprovider fetch_txns tlb ic fetched t_fetch Hmatching
    Hsingle Hpaging Hsatp Hstatus Hlegal) as (tlb' & Hbody).
  pose proof (scalar_exact_board_observed_routed_fld_reflects sys h s
    (input_step_no i) half tlb ic tlb' _ fetch_txns fetched t_fetch waiting final final_mem trace
    Hquadrant Hfunct3 Hfp Hexact Hwait Hnone Hmatching Hpaging Hsatp Hstatus Hlegal Heffective_pmm
    Hcoherent Hbody Hrun) as Hround.
  cbv zeta in Hround.
  destruct Hround as (bytes & data & devices & Hdevices &
    Hsource & Hprojection & Hwaiting & Hmemory & Houtcome & Hclock & Hnext & Hcontrols).
  set (retired := retire_to (write_freg (set_icache (set_tlb h tlb') ic)
    (rvc_reg (bv_extract 2 3 half)) (scalar_fp_load_bytes_value Fp64 bytes)) (bv_add_Z (hart_pc h) 2)) in *.
  set (sys_final := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))) in *.
  assert (Hnext_boundary :
      scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final retired final).
  { split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
    split.
    - eapply rt_trans; [exact Hreach|].
      destruct Hclock as [[Hschedule _ _] _].
      exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
    - split; [|exact Hnext].
      change (icache_byte_matches_ram (sys_ram sys) ic).
      destruct Hmatching as (Hsource_fetch & Hfetch_bus & _).
      exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys)
        ltac:(split; [reflexivity | apply Z.le_refl]) Hcoherent Hsource_fetch Hfetch_bus)). }
  exists sys_final, retired, (mkHartMacroObservation HRetired (fetch_txns ++ data)).
  split; [exact Hmemory|]. split; [exact Hnext_boundary|].
  split; [exact Hsource|]. split.
  - change (matches (board_mmio_trace board (fetch_txns ++ data))).
    exact (eq_ind_r matches Hdevices Hprojection).
  - split; [now rewrite Hexit|exact Hclock].
Qed.

Theorem scalar_exact_board_observed_routed_fld_source_matcher
    `{FloatOps} initial_ram disk sectors matches :
  scalar_exact_board_source_labelled_matcher initial_ram disk sectors
    (scalar_exact_board_observed_routed_fld_success_input initial_ram disk sectors matches).
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_routed_fld_success
    initial_ram disk sectors matches i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (sys' & h' & obs & Hmem & Hnext & Hsource & Hprojection & Hobs & Hclock).
  exists sys', h', obs. split; [exact Hmem|]. split; [exact Hnext|].
  destruct Hclock as [[Hsilent _ _] _].
  split; [split; [right; now exists sys|exact Hsilent]|exact Hobs].
Qed.
