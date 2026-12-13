(** * Replay observed aligned floating-point RAM writes *)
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

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedStore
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

Definition scalar_exact_board_observed_fp_aligned_store_admission
    (require_coherence : bool) i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info raw fmt,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      forall sys h tlb ic txns fetched t_fetch,
        R_scalar_exact_board_boundary 0x80000000 sys h s ->
        mem = board_memory sys ->
        scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
          (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
          (ST.F_Base raw) tlb fetched t_fetch ->
        let cs := hart_csr h in
        let priv := hart_priv h in
        let va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw))) in
        hart_scalar_paging_profile h /\
        hart_satp_mode_legal h /\
        scalar_mstatus_mode_legal (csr_mstatus cs) /\
        sv39_pmp_addresses_legal (csr_pmp cs) /\
        scalar_pmm_disabled s (effective_priv cs priv AccStore) /\
        is_aligned va (scalar_fp_access_width fmt) = true /\
        (forall walk pa tlb',
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
          bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
          0x80000000 <= bv_unsigned pa /\
          (require_coherence = true -> icache_byte_matches_ram (sys_ram sys) ic ->
           icache_byte_matches_ram
             (mem_write_bytes (sys_ram sys) pa
               (word_to_le_bytes (scalar_fp_access_width fmt) (read_freg h (bv_extract 20 5 raw)))) ic)).

Definition scalar_exact_board_observed_fp_aligned_store_input :=
  scalar_exact_board_observed_fp_aligned_store_admission true.

Definition scalar_exact_board_observed_fp_aligned_store_repair_input :=
  scalar_exact_board_observed_fp_aligned_store_admission false.

Local Lemma scalar_exact_board_observed_fp_aligned_store_round
    require_coherence initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_fetch_fault_invariant SailFloatOps initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_fp_aligned_store_admission require_coherence i s (board_memory sys) ->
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
    as (info & raw & fmt & Htyped & Hcompressed & Hbits & Hopcode & Hwidth & Hprofile).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    raw Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  destruct (Hprofile sys h tlb ic txns fetched t_fetch Hboundary eq_refl Hmatch)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Hpmm & Haligned & Hroute).
  destruct (@scalar_exact_board_observed_fp_aligned_store_reflects SailFloatOps sys h s (input_step_no i)
    raw fmt tlb ic txns fetched t_fetch waiting final final_mem trace Hopcode Hwidth Hfs
    Hboundary Hwait Hnone Hmatch Hpaging Hsatp Hstatus Hpmp Hpmm Haligned
    (fun pa walk tlb' Htrans Hbus => proj1 (Hroute walk pa tlb' Htrans Hbus)) Hfixed Hretired)
    as (data_txns & retired & Hlabel & _ & _ & Hrom & Hclocked & Hexact & Hcontrols & Hic
      & pa & walk & tlb2 & Htrans & Hwalk & Hram).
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
    apply (proj2 (Hroute walk pa tlb2 Htrans Hwalk) Hrequires).
    exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
      (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
      Hcoherent Hsource Hbus)).
Qed.

Theorem scalar_exact_board_observed_fp_aligned_store_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_aligned_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv _ Hadmit Hrun.
  destruct (scalar_exact_board_observed_fp_aligned_store_round true initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinv Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & Hcache).
  exists sys1, h1, observation.
  split; [exact Hmem|].
  destruct Hround as [Hsource Hobserved Hclocked [Hreach Hboundary] Hcontrols].
  constructor; try assumption.
  exact (conj Hreach (conj (Hcache eq_refl) Hboundary)).
Qed.

Theorem scalar_exact_board_observed_fp_aligned_store_repair_matcher
    initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_aligned_store_repair_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinv _ Hadmit Hrun.
  destruct (scalar_exact_board_observed_fp_aligned_store_round false initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinv Hadmit Hrun)
    as (sys1 & h1 & observation & Hmem & Hround & _).
  destruct (@scalar_exact_board_cache_repairable_round_relaxed SailFloatOps initial_ram disk sectors
    i sys h s waiting sys1 h1 final trace observation Hround)
    as (sys2 & h2 & _ & Hrepair & Hinv2 & Hmem2).
  exists sys1, h1, observation, sys2, h2.
  exact (conj Hmem (conj Hround (conj Hrepair (conj (eq_sym Hmem2) Hinv2)))).
Qed.

Definition scalar_exact_board_integer_or_fp_store_repair_input initial_ram disk sectors i s mem :=
  @scalar_exact_board_generated_store_repair_admission SailFloatOps initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fp_aligned_store_repair_input i s mem.

Theorem scalar_exact_board_integer_or_fp_store_repair_matcher initial_ram disk sectors :
  @scalar_exact_board_cache_repairable_matcher SailFloatOps initial_ram disk sectors
    (scalar_exact_board_integer_or_fp_store_repair_input initial_ram disk sectors).
Proof.
  intros i sys h s waiting final final_mem trace Hinv Hpmm [Hint | Hfp] Hrun.
  - exact (@scalar_exact_board_generated_store_repair_matcher SailFloatOps initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hint Hrun).
  - exact (scalar_exact_board_observed_fp_aligned_store_repair_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinv Hpmm Hfp Hrun).
Qed.
