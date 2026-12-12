(** * Replay observed split floating-point RAM writes *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect ScalarAccessGeometry.
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedSplitRvcFpStore
  ScalarAccessBoardExactPmaObservedSingleRangeRvcFpStore ScalarAccessBoardExactPmaRetiredCompressedFetch
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary
  ScalarAccessBoardExactPmaCacheRepairableRound
  ScalarAccessBoardExactPmaCacheRepairableSchedule
  ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_observed_split_rvc_fp_store_admission
    (stack require_coherence : bool) i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info first,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      forall half : word16, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      bv_extract 0 2 half = Z_to_bv 2 (if stack then 2 else 0) /\
      bv_extract 13 3 half = Z_to_bv 3 5 /\
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
          (ST.F_RVC half) tlb fetched t_fetch ->
        let cs := hart_csr h in
        let priv := hart_priv h in
        let va := bv_add (read_xreg h (rvc_fp_store_base stack half)) (sext64 (rvc_fp_store_immediate stack half)) in
        hart_scalar_paging_profile h /\
        hart_satp_mode_legal h /\
        scalar_mstatus_mode_legal (csr_mstatus cs) /\
        sv39_pmp_addresses_legal (csr_pmp cs) /\
        scalar_pmm_disabled s (effective_priv cs priv AccStore) /\
        let w := W8 in
        let bytes := word_to_le_bytes w (read_freg h (rvc_fp_store_source stack half)) in
        first = 4096 - bv_unsigned va mod 4096 /\
        first < width_bytes_Z w /\
        translation_active cs (effective_priv cs priv AccStore) = true /\
        scalar_exact_board_split_store_ram_base (set_tlb h tlb) (sys_ram sys) va first bytes /\
        (require_coherence = true -> forall pa_low pa_high walk_low walk_high mid_tlb tlb',
          let mid_ram := mem_write_bytes (sys_ram sys) pa_low (firstn (Z.to_nat first) bytes) in
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
          bus_txns_step bus walk_low (sys_ram sys) (sys_ram sys) ->
          translate_addr_direct cfg cs mid_tlb priv AccStore (@add_vec_int 64 va first)
            walk_high (TransOk pa_high tlb') ->
          bus_txns_step bus walk_high mid_ram mid_ram ->
          icache_byte_matches_ram (sys_ram sys) ic ->
          icache_byte_matches_ram (mem_write_bytes mid_ram pa_high (skipn (Z.to_nat first) bytes)) ic).

Definition scalar_exact_board_observed_split_rvc_fp_store_input stack :=
  scalar_exact_board_observed_split_rvc_fp_store_admission stack true.

Definition scalar_exact_board_observed_split_rvc_fp_store_repair_input stack :=
  scalar_exact_board_observed_split_rvc_fp_store_admission stack false.

Local Lemma scalar_exact_board_observed_split_rvc_fp_store_round
    stack require_coherence initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_fetch_fault_invariant SailFloatOps initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_split_rvc_fp_store_admission stack require_coherence i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys1 h1 observation,
    final_mem = board_memory sys1 /\
    @scalar_exact_board_cache_repairable_round SailFloatOps initial_ram disk sectors
      i sys h s waiting sys1 h1 final trace observation /\
    (require_coherence = true -> icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
Proof.
  intros Hinvariant (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & first & Htyped & Hcompressed & Hdecode).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    Hinvariant Hfixed Hretired Htyped Hcompressed)
    as (Hwait & half & txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  destruct (Hdecode half Hbits) as (Hq & Hf & Hprofile).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  destruct (Hprofile sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Hpmm & Hfirst & Hcross & Htranslated & Hroute & Hpreserve).
  set (va := bv_add (read_xreg h (rvc_fp_store_base stack half))
    (sext64 (rvc_fp_store_immediate stack half))) in *.
  set (width := width_bytes_Z (W8)) in *.
  assert (Hbounds : 0 < first < width).
  { split; [|exact Hcross]. rewrite Hfirst.
    pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width =
    ST.returnM (first, width - first)).
  { assert (Hwidth_range : 1 <= width <= 8) by
      (cbv [width width_bytes_Z width_bytes]; lia).
    pose proof (sail_scalar_page_split va width Hwidth_range) as Hpage.
    unfold scalar_first_page_bytes in Hpage. rewrite <- Hfirst in Hpage.
    now rewrite Z.min_r in Hpage by lia. }
  destruct (@scalar_exact_board_observed_split_rvc_fp_store_by_quadrant SailFloatOps stack sys h s (input_step_no i)
    half first tlb ic txns fetched t_fetch waiting final final_mem trace Hq Hf Hfs
    Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hpmm Hbounds Hsplit Htranslated Hroute Hfixed Hretired)
    as (data_txns & retired & Hlabel & _ & _ & Hrom & Hclocked & Hexact & Hcontrols & Hic
      & pa_low & pa_high & walk_low & walk_high & mid_tlb & tlb2
      & Htrans_low & Hwalk_low & Htrans_high & Hwalk_high & Hram).
  exists (scalar_source_board_tick (scalar_source_board retired sys (sail_main_ram final_mem))), retired,
    (mkHartMacroObservation HRetired (txns ++ data_txns)).
  split; [destruct final_mem; cbn in Hrom |- *; now rewrite Hrom|].
  split.
  - constructor.
    + exact Hlabel.
    + now rewrite Hexit.
    + exact Hclocked.
    + split; [|exact Hexact].
      destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    + exact Hcontrols.
  - intro Hrequires.
    destruct Hmatch as (Hsource & Hbus & _).
    change (icache_byte_matches_ram (sail_main_ram final_mem) (hart_icache retired)).
    rewrite Hic, Hram.
    eapply (Hpreserve Hrequires); try eassumption.
    exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic (sys_ram sys) ltac:(lia)
      Hcoherent Hsource Hbus)).
Qed.

Theorem scalar_exact_board_observed_split_rvc_fp_store_outcome_matcher
    stack initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_observed_split_rvc_fp_store_input stack).
Proof.
  intros i sys h s waiting final final_mem trace Hinv _ Hadmit Hrun.
  destruct (scalar_exact_board_observed_split_rvc_fp_store_round stack true initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinv Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & Hcache).
  exists sys1, h1, observation.
  split; [exact Hmem|].
  destruct Hround as [Hsource Hobserved Hclocked [Hreach Hboundary] Hcontrols].
  constructor; try assumption.
  exact (conj Hreach (conj (Hcache eq_refl) Hboundary)).
Qed.

Theorem scalar_exact_board_observed_split_rvc_fp_store_repair_matcher
    stack initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_observed_split_rvc_fp_store_repair_input stack).
Proof.
  intros i sys h s waiting final final_mem trace Hinv _ Hadmit Hrun.
  destruct (scalar_exact_board_observed_split_rvc_fp_store_round stack false initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinv Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & _).
  destruct (@scalar_exact_board_cache_repairable_round_relaxed SailFloatOps initial_ram disk sectors
    i sys h s waiting sys1 h1 final trace observation Hround)
    as (sys2 & h2 & _ & Hrepair & Hinv2 & Hmem2).
  exists sys1, h1, observation, sys2, h2.
  exact (conj Hmem (conj Hround (conj Hrepair (conj (eq_sym Hmem2) Hinv2)))).
Qed.

Definition scalar_exact_board_observed_split_compressed_fp_store_input i s mem :=
  exists stack, scalar_exact_board_observed_split_rvc_fp_store_input stack i s mem.

Definition scalar_exact_board_observed_split_compressed_fp_store_repair_input i s mem :=
  exists stack, scalar_exact_board_observed_split_rvc_fp_store_repair_input stack i s mem.

Theorem scalar_exact_board_observed_split_compressed_fp_store_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_split_compressed_fp_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm [stack Hadmit] Hrun.
  exact (scalar_exact_board_observed_split_rvc_fp_store_outcome_matcher
    stack initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun).
Qed.

Theorem scalar_exact_board_observed_split_compressed_fp_store_repair_matcher
    initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_split_compressed_fp_store_repair_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm [stack Hadmit] Hrun.
  exact (scalar_exact_board_observed_split_rvc_fp_store_repair_matcher
    stack initial_ram disk sectors i sys h s waiting final final_mem trace Hinv Hpmm Hadmit Hrun).
Qed.
