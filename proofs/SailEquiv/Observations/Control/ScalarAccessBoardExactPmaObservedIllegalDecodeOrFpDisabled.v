(** * Replay a base illegal instruction with FP disabled or an illegal source decode *)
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
  ScalarAccessBoardExactPmaIllegal ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ActiveOpImm ScalarAccessActiveFetchInstructionBits ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardControls MacroSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reachable_observed_base_illegal_decode_or_fp_disabled_round_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_compressed info = false ->
  (forall word : word32,
    ST.instr_info_instbits info = word ->
    (decode32 word = None \/
      exists ins, decode32 word = Some ins /\ is_fp_instr ins = true /\
        fp_enabled (hart_csr h) = false) /\
    forall fetched tlb ic,
    R_hart (set_icache (set_tlb h tlb) ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    exists decoded_trace, sail_run (with_registers reject_effects)
      (Sail.ext_decode word) fetched (ST.ILLEGAL word) fetched decoded_trace) ->
  exists (word : word32) fetch_txns tlb ic sys' h',
    ST.instr_info_instbits info = word /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 word (decode32 word) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr) (zext64 word)) fetch_txns)
      h' (sys_ram sys') /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace
      (HTrap false (exception_code ExcIllegalInstr) (zext64 word)) /\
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
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    (exception_code ExcIllegalInstr) tval Hinvariant Hactual Hobserve)
    as (Hwait & observed & executed & ti & td & ta & fetch_txns & source &
      result & tlb & fetched & t_fetch & _ & _ & Hdispatch & Hrun & Hobserved & _ & Hsafe & Hmatch).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
    _ s (board_memory sys) waiting final final_mem trace waiting final final_mem trace
    Hactual Hactual _ _ Hobserved Htyped) as Hselected.
  assert (Hstep : observed = ST.Step_Execute (ST.Illegal_Instruction tt, info))
    by exact (f_equal smo_raw_step Hselected).
  subst observed.
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hfetch & _).
  pose proof (sail_scalar_run_hart_active_fetch_bits board step_no
    (sample_retirement_state (sail_mip_before_callback s)) (board_memory sys) fetched
    (board_memory sys) result td t_fetch executed ta (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    Hdispatch Hfetch Hrun) as Horigin.
  assert (Hbase : result = ST.F_Base (ST.instr_info_instbits info)).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & Hrvc & _)]; [now rewrite Hword|].
    rewrite Hcompressed in Hrvc. discriminate. }
  set (word := ST.instr_info_instbits info) in Hbase.
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 word (decode32 word) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  destruct (Hdecoders word eq_refl) as (Hsource_decode & Hsail_decode).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no
    waiting final final_mem trace (exception_code ExcIllegalInstr) tval Hboundary Hwait Hactual Hobserve)
    as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hstatus & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 word (decode32 word) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  assert (Hcanonical_body : forall t_dispatch,
    R_hart (set_icache (set_tlb h tlb) ic)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt
      (ST.register_lookup sail_priv_reg (sample_retirement_state (sail_mip_before_callback s))))
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) None
      (sample_retirement_state (sail_mip_before_callback s), board_memory sys) t_dispatch ->
    sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
      (ST.F_Base word) (fetched, board_memory sys) t_fetch ->
    exists actual_info body_trace,
      ST.instr_info_instbits actual_info = word /\
      sail_run handle (Sail.run_hart_active step_no)
        (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
        (ST.Step_Execute (ST.Illegal_Instruction tt, actual_info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), board_memory sys) body_trace).
  { intros t_dispatch Hpost Hmisa Hlanding Hdispatch_ Hfetch_.
    destruct (sail_scalar_active_base_illegal board (board_memory sys)
      (sample_retirement_state (sail_mip_before_callback s)) fetched step_no word t_dispatch [] t_fetch
      (Hsail_decode fetched tlb ic Hpost Hmisa) Hdispatch_
      ltac:(rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any; constructor)
      Hfetch_ Hlanding) as (tb & Hbody).
    exists (active_base_instruction_info (sample_retirement_state (sail_mip_before_callback s))
      word (ST.ILLEGAL word) false), tb.
    split; [|exact Hbody].
    change (@Sail.zero_extend' 32 32 word = word).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 word (decode32 word)
    (ST.F_Base word) fetch_txns tlb ic fetched t_fetch Hboundary Hwait Hnone Hmatch
    Hcanonical_body ltac:(
      intro Hsource_fetch;
      destruct Hsource_decode as [Hdecode | (ins & Hdecode & Hfp & Hdisabled)];
      rewrite Hdecode in Hsource_fetch;
      [eapply StepUsing_IllegalInstr | eapply StepUsing_FP_Disabled]; eassumption)
    Hsafe Hepc Hsd (fun _ => Hstatus) (Hvec (exception_code ExcIllegalInstr)))
    as (expected & expected_trace & Hmacro_source & Hexpected_run & _ & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hexpected_run)
    as (_ & Hend & Hmemory & _).
  subst expected.
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 word)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists word, fetch_txns, tlb, ic, sys', h'.
  split; [reflexivity|]. split; [exact Hsource|]. split; [exact Hmacro_source|].
  split; [exact Hclock|]. split.
  2: { split; [exact Hmemory|]. split; [|exact Hcontrols].
       exact Hobserve. }
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.

Definition scalar_exact_board_observed_illegal_decode_or_fp_disabled_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  (forall h, R_hart h s -> fp_enabled (hart_csr h) = false) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      forall word : word32,
        ST.instr_info_instbits info = word ->
        (decode32 word = None \/
          exists ins, decode32 word = Some ins /\ is_fp_instr ins = true) /\
        forall fetched h,
          R_hart h (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
          ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
          fp_enabled (hart_csr h) = false ->
          exists decoded_trace, sail_run (with_registers reject_effects)
            (Sail.ext_decode word) fetched (ST.ILLEGAL word) fetched decoded_trace.

Theorem scalar_exact_board_observed_illegal_decode_or_fp_disabled_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_illegal_decode_or_fp_disabled_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hfs & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hdecoders).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  assert (Hstate : R_hart h s).
  { apply (scalar_exact_boundary_hart _ _ _ _ (proj2 (proj2 Hinvariant))). }
  assert (Hdecode : forall word : word32, ST.instr_info_instbits info = word ->
    (decode32 word = None \/
      exists ins, decode32 word = Some ins /\ is_fp_instr ins = true /\
        fp_enabled (hart_csr h) = false) /\
    forall fetched tlb ic,
      R_hart (set_icache (set_tlb h tlb) ic)
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
      ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
      exists decoded_trace, sail_run (with_registers reject_effects)
        (Sail.ext_decode word) fetched (ST.ILLEGAL word) fetched decoded_trace).
  { intros word Hword. destruct (Hdecoders word Hword) as (Hsource & Hsail).
    split.
    - destruct Hsource as [Hnone | (ins & Hsome & Hfp)].
      + now left.
      + right. exists ins. repeat split; auto.
    - intros fetched tlb ic Hhart Hmisa.
      eapply Hsail; [exact Hhart|exact Hmisa|].
      change (fp_enabled (hart_csr h) = false). now apply Hfs. }
  destruct (scalar_exact_board_reachable_observed_base_illegal_decode_or_fp_disabled_round_with_controls
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    Hinvariant Hrun Htyped Hcompressed Hdecode)
    as (word & fetch_txns & tlb & ic & sys' & h' & _ & _ & Hlabel & Hclock & Hnext & Hmem & Hobserve & Hcontrols).
  exists sys', h', (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 word)) fetch_txns).
  split; [exact Hmem|]. constructor.
  - exact Hlabel.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr) (zext64 word))).
    now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
