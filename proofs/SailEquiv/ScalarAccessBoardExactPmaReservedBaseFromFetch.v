(** * Construct an exact-board base-illegal round from a matched fetch *)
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
  BoardMmioTrace ScalarAccessBoardExactPmaSourceLabelledProjection
  RvcAddiComposition EcallEbreakEquiv_CDecode JumpAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence ICacheBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaIllegal ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ActiveOpImm ScalarAccessActiveFetchInstructionBits ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaReservedBaseOpcode
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessExactBoardRegisterReplayBeforeInstruction
  ScalarAccessBoardControls MacroSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_reserved_base_from_fetch `{FloatOps}
    initial_ram disk sectors i sys h s :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, board_memory sys) None (sampled, board_memory sys) trace) ->
  (exists fetched trace, sail_run handle (Sail.fetch tt) (sampled, board_memory sys)
    (ST.F_Base scalar_reserved_base_word) (fetched, board_memory sys) trace) ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reserved_base_word)) fetch_txns) h' (sys_ram sys') /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (board_memory sys) false trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reserved_base_word)) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board fetch_txns = nil /\
    sys_ram sys' = sys_ram sys /\
    exists tlb ic, h' = apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) (zext64 scalar_reserved_base_word).
Proof.
  intros sampled (Hreach & Hcoherent & Hboundary) Hwait Hdispatch (actual_fetched & actual_trace & Hactual).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & Hepc & Hsd & Hstatus & Hvec & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & Hsafe & Hmatch).
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hfetch & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hactual) as (Hresult & _ & _).
  subst result.
  set (word := scalar_reserved_base_word) in Hagree, Hmatch.
  assert (Hexact : exists ic, source = FetchOk 4 word (decode32 word) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  unfold word in Hmatch, Hsource.
  rewrite scalar_reserved_base_source_decode in Hmatch, Hsource.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 4 word None tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  assert (Hdecode : forall regs, exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode word) regs (ST.ILLEGAL word) regs tr).
  { intro regs. unfold word. rewrite scalar_reserved_base_sail_decode.
    exists nil. constructor. }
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
      sail_run handle (Sail.run_hart_active (input_step_no i))
        (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
        (ST.Step_Execute (ST.Illegal_Instruction tt, actual_info))
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), board_memory sys) body_trace).
  { intros t_dispatch _ Hmisa Hlanding Hdispatch_ Hfetch_.
    destruct (sail_scalar_active_base_illegal board (board_memory sys)
      (sample_retirement_state (sail_mip_before_callback s)) fetched (input_step_no i) word t_dispatch [] t_fetch
      (Hdecode fetched) Hdispatch_
      ltac:(rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any; constructor)
      Hfetch_ Hlanding) as (tb & Hbody).
    exists (active_base_instruction_info (sample_retirement_state (sail_mip_before_callback s))
      word (ST.ILLEGAL word) false), tb.
    split; [|exact Hbody].
    change (@Sail.zero_extend' 32 32 word = word).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s (input_step_no i) 4 word None
    (ST.F_Base word) fetch_txns tlb ic fetched t_fetch Hboundary Hwait Hnone Hmatch
    Hcanonical_body ltac:(intro Hsource_fetch; eapply StepUsing_IllegalInstr; eassumption)
    Hsafe Hepc Hsd (fun _ => Hstatus) (Hvec (exception_code ExcIllegalInstr)))
    as (final & trace & Hmacro_source & Hrun & Hobserve & Hclock & Hboundary_new & Hcontrols).
  set (h' := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 word)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace, fetch_txns.
  split; [exact Hrun|]. split; [exact Hmacro_source|]. split; [exact Hobserve|].
  split; [exact Hclock|]. split.
  2: { split; [exact Hcontrols|]. split.
       - exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys)
           fetch_txns (FetchOk 4 word None tlb ic) Hsource Hbus).
       - split; [reflexivity|]. exists tlb, ic. reflexivity. }
  split.
  - destruct Hclock as [[Hschedule _ _] _].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hboundary_new].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.
