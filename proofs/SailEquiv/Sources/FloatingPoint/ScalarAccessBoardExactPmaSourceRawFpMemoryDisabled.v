(** * Source-driven illegal base floating-point memory instructions with FS off *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv ClockBridge PCBridge FenceEquiv IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler ScalarAccessIllegalDispatch
  ScalarAccessFpDisabledGuard ScalarAccessFpMemoryDisabledDecode ScalarAccessRawFpMemoryEncoding
  ScalarAccessFpLoadExecution ActiveOpImm
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaIllegal ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  MachineRegisterEquiv ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardControls MacroSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_source_raw_fp_memory_disabled_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = false /\
  exists raw fetch_txns tlb ic fmt,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    (bv_extract 0 7 raw = Z_to_bv 7 0x07 \/
     bv_extract 0 7 raw = Z_to_bv 7 0x27) /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt.

Definition scalar_exact_board_source_raw_fp_memory_disabled_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    scalar_exact_board_source_raw_fp_memory_disabled_case sys h.

Theorem scalar_exact_board_source_raw_fp_memory_disabled_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false -> macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_memory_disabled_case sys h ->
  sail_macro_step (sail_scalar_physical_effects board) (input_step_no i)
    (input_exit_wait i) (input_tick i) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting trace
      (macro_boundary_outcome obs).
Proof.
  intros [(Hreach & Hcoherent & Hboundary) Hpmm] Hexit Htick
    (Hwait & Hnone & Hfs & raw & fetch_txns & tlb & ic & fmt &
     Hsource & Hbus & Hopcode & Hwidth) Hrun.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hactual.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & Hepc & Hsd & Hstatus & Hvec & _).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s fetch_txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hsource Hbus)
    as (_ & fetched & t_fetch & Hsafe & Hmatch).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 raw (decode32 raw) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  set (step_no := input_step_no i).
  assert (Hcanonical_body : forall td,
    R_hart (set_icache (set_tlb h tlb) ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt
      (ST.register_lookup sail_priv_reg (sample_retirement_state (sail_mip_before_callback s))))
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) None
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) td ->
    sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
      (ST.F_Base raw) (fetched, board_memory sys) t_fetch ->
    exists actual_info body_trace,
      ST.instr_info_instbits actual_info = raw /\
      sail_run handle (Sail.run_hart_active step_no)
        (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
        (ST.Step_Execute (ST.Illegal_Instruction tt, actual_info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), board_memory sys) body_trace).
  { intros td Hpostfetch Hmisa Hlanding Hdispatch Hfetch.
    destruct (scalar_sail_fp_memory_width_disabled_before_nextpc
      reject_effects _ fetched _ (scalar_fp_mem_width fmt) Hpostfetch Hfs
      ltac:(destruct fmt; [left|right]; reflexivity)) as (width_trace & Hguard).
    assert (Hsail_decode : exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode raw) fetched (ST.ILLEGAL raw) fetched tr).
    { destruct Hopcode as [Hload | Hstore].
      - eapply scalar_sail_decode_fp_load_disabled_from_width_guard; eassumption.
      - eapply scalar_sail_decode_fp_store_disabled_from_width_guard; eassumption. }
    destruct (sail_scalar_active_base_illegal board (board_memory sys)
      (sample_retirement_state (sail_mip_before_callback s)) fetched step_no raw td [] t_fetch
      Hsail_decode Hdispatch ltac:(rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any; constructor)
      Hfetch Hlanding) as (tb & Hbody).
    exists (active_base_instruction_info (sample_retirement_state (sail_mip_before_callback s))
      raw (ST.ILLEGAL raw) false), tb.
    split; [|exact Hbody].
    change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  destruct (@scalar_exact_board_illegal_from_matched_fetch_with_controls SailFloatOps sys h s step_no 4 raw (decode32 raw)
    (ST.F_Base raw) fetch_txns tlb ic fetched t_fetch Hboundary Hwait Hnone Hmatch
    Hcanonical_body ltac:(intro Hfetch;
      destruct Hopcode as [Hload | Hstore];
      [rewrite (scalar_decode_raw_fp_load raw fmt Hload Hwidth) in Hfetch
      |rewrite (scalar_decode_raw_fp_store raw fmt Hstore Hwidth) in Hfetch];
      eapply StepUsing_FP_Disabled; try eassumption; reflexivity)
    Hsafe Hepc Hsd (fun _ => Hstatus) (Hvec (exception_code ExcIllegalInstr)))
    as (expected & expected_trace & Hmacro_source & Hexpected & Hobserve & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hexpected)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst expected expected_trace waiting.
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 raw)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  set (obs := mkHartMacroObservation
    (HTrap false (exception_code ExcIllegalInstr) (zext64 raw)) fetch_txns).
  exists sys', h', obs.
  split; [exact Hmemory|].
  destruct Hclock as [[Hpath _ _] _].
  split.
  - split.
    + split.
      * eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
        unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm).
  - split.
    + exact (conj (or_introl Hmacro_source) Hpath).
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_fp_memory_disabled_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_memory_disabled_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  eapply scalar_exact_board_source_raw_fp_memory_disabled_step;
    [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
  exact (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl).
Qed.
