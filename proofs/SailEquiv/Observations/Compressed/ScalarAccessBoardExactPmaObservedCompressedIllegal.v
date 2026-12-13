(** * Replay an observed compressed illegal instruction when both decoders reject it *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv ClockBridge PCBridge FenceEquiv IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler ScalarAccessIllegalDispatch
  RvcAddiComposition EcallEbreakEquiv_CDecode JumpAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaIllegal ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardControls MacroSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_compressed_illegal_round_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_compressed info = true ->
  (forall half : word16,
    ST.instr_info_instbits info = bv_zero_extend 32 half ->
    decode16 half = None /\
    forall fetched, ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    exists decoded_trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched (ST.C_ILLEGAL half) fetched decoded_trace) ->
  exists (half : word16) fetch_txns tlb ic sys' h',
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) None tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr) (zext64 (zext32 half))) fetch_txns)
      h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace
      (HTrap false (exception_code ExcIllegalInstr) (zext64 (zext32 half))) /\
    scalar_board_controls_preserved s final.
Proof.
  intros initial Hinvariant Hactual Htyped Hcompressed Hdecoders.
  set (tval := zext64 (ST.instr_info_instbits info)).
  assert (Hobserve : sail_macro_observes_hart_outcome handle step_no false s (board_memory sys)
    waiting trace (HTrap false (exception_code ExcIllegalInstr) tval)).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome (Sail.make_instr_exception_context
      (ST.E_Illegal_Instr tt) (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) =
      Some (HTrap false (exception_code ExcIllegalInstr) tval)).
    rewrite scalar_illegal_instr_exception_context. unfold tval.
    reflexivity. }
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace (exception_code ExcIllegalInstr)
    tval (ST.Illegal_Instruction tt) info Hinvariant Hactual Hobserve Htyped Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & Hsafe).
  destruct (Hdecoders half Hbits) as (Hsource_decode & Hsail_decode).
  rewrite Hsource_decode in Hmatch.
  pose proof Hmatch as (Hsource & Hbus & _).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no
    waiting final final_mem trace (exception_code ExcIllegalInstr) tval Hboundary Hwait Hactual Hobserve)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hstatus & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 2 (zext32 half) None tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  assert (Hcanonical_body : forall td,
    R_hart (set_icache (set_tlb h tlb) ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt
      (ST.register_lookup sail_priv_reg (sample_retirement_state (sail_mip_before_callback s))))
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) None
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) td ->
    sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
      (ST.F_RVC half) (fetched, board_memory sys) t_fetch ->
    exists actual_info body_trace,
      ST.instr_info_instbits actual_info = zext32 half /\
      sail_run handle (Sail.run_hart_active step_no)
        (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
        (ST.Step_Execute (ST.Illegal_Instruction tt, actual_info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2), board_memory sys) body_trace).
  { intros td _ Hmisa Hlanding Hdispatch Hfetch.
    assert (HC : sail_misa_c_enabled fetched).
    { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa. apply bv_eq. reflexivity. }
    destruct (sail_scalar_active_compressed_illegal board (board_memory sys)
      (sample_retirement_state (sail_mip_before_callback s)) fetched step_no half td [] t_fetch HC
      (Hsail_decode fetched Hmisa) Hdispatch ltac:(rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any; constructor)
      Hfetch Hlanding) as (tb & Hbody).
    exists (active_rvc_redirect_info half (sample_retirement_state (sail_mip_before_callback s))
      (ST.C_ILLEGAL half) (ST.C_ILLEGAL half) false), tb.
    exact (conj eq_refl Hbody). }
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 2 (zext32 half) None
    (ST.F_RVC half) fetch_txns tlb ic fetched t_fetch Hboundary Hwait Hnone Hmatch
    Hcanonical_body ltac:(intro Hfetch; eapply StepUsing_IllegalInstr; eassumption)
    Hsafe Hepc Hsd (fun _ => Hstatus) (Hvec (exception_code ExcIllegalInstr)))
    as (expected & expected_trace & Hmacro_source & Hrun & _ & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (_ & Hend & Hmemory & _).
  subst expected.
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 (zext32 half))).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists half, fetch_txns, tlb, ic, sys', h'.
  split; [exact Hbits|]. split; [exact Hsource|]. split; [exact Hmacro_source|].
  split; [exact Hclock|]. split.
  2: { split; [exact Hmemory|]. split; [|exact Hcontrols].
       unfold tval in Hobserve. now rewrite Hbits in Hobserve. }
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.

Corollary scalar_exact_board_reachable_observed_compressed_illegal_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_compressed info = true ->
  (forall half : word16,
    ST.instr_info_instbits info = bv_zero_extend 32 half ->
    decode16 half = None /\
    forall fetched, ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    exists decoded_trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) fetched (ST.C_ILLEGAL half) fetched decoded_trace) ->
  exists (half : word16) fetch_txns tlb ic sys' h',
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) None tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr) (zext64 (zext32 half))) fetch_txns)
      h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros initial Hinvariant Hactual Htyped Hcompressed Hdecoders.
  destruct (scalar_exact_board_reachable_observed_compressed_illegal_round_with_controls
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    Hinvariant Hactual Htyped Hcompressed Hdecoders)
    as (half & fetch_txns & tlb & ic & sys' & h' & Hbits & Hfetch & Hsource & Hclock & Hnext & Hmem & _).
  exists half, fetch_txns, tlb, ic, sys', h'.
  exact (conj Hbits (conj Hfetch (conj Hsource (conj Hclock (conj Hnext Hmem))))).
Qed.

Definition scalar_exact_board_observed_compressed_illegal_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = true /\
      forall half : word16,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        decode16 half = None /\
        forall fetched, ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
        exists decoded_trace, sail_run (with_registers reject_effects)
          (Sail.ext_decode_compressed half) fetched (ST.C_ILLEGAL half) fetched decoded_trace.

Theorem scalar_exact_board_observed_compressed_illegal_is_framed `{FloatOps}
    initial_ram disk sectors i s mem :
  scalar_exact_board_observed_compressed_illegal_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant _ Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hdecoders).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_illegal_round_with_controls
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    Hinvariant Hrun Htyped Hcompressed Hdecoders)
    as (half & fetch_txns & tlb & ic & sys' & h' & _ & _ & Hlabel & Hclock & Hnext & Hmem & Hobserve & Hcontrols).
  exists sys', h', (exception_code ExcIllegalInstr), (zext64 (zext32 half)), fetch_txns.
  split; [exact Hmem|]. constructor; try assumption.
  now rewrite Hexit.
Qed.
