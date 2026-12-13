(** * Replay a typed XRET using the exact board's privilege partition *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule HartStateEquiv
  ClockBridge PCBridge TrapEquivProjection SailIrqUpdate IrqEquivUpdateFull ICacheBoundary
  MachineRegisterEquiv PrivEquiv_MretSret
  ScalarAccessActiveFetchInstructionBits ScalarAccessActiveLoad ActiveOpImm
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaIllegal ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardReturn ScalarAccessReturnBody ScalarAccessReachableReturnProfile ScalarAccessSourceBoardMacro
  ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaObservedIllegalXret ScalarAccessBoardExactPmaXret.
From RocqVMProofs.SailEquiv Require ActualResetRHart.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Definition xret_tval sret := zext64 (scalar_return_raw sret).
Local Definition xret_outcome sret (retired : bool) :=
  if retired then HRetired else HTrap false (exception_code ExcIllegalInstr) (xret_tval sret).
Local Definition xret_result (retired : bool) :=
  if retired then ST.Retire_Success tt else ST.Illegal_Instruction tt.

Lemma scalar_observed_xret_permission_partition h s sret : R_hart h s ->
  scalar_exact_board_xret_permitted s sret \/ scalar_source_xret_illegal h sret.
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege _ _ Hrelated) as Hpriv.
  change (ST.register_lookup PrivEquiv_MretSret.sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  pose proof (MachineRegisterEquiv.R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrelated)) as Hstatus.
  unfold scalar_exact_board_xret_permitted, scalar_source_xret_illegal.
  rewrite Hpriv, Hstatus. destruct sret, (hart_priv h); cbn beta iota zeta.
  - right. now left.
  - destruct (bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit) eqn:Htsr.
    + right. right. now split.
    + left. right. split; [reflexivity|].
      first [reflexivity | exact Htsr].
  - left. now left.
  - right. discriminate.
  - right. discriminate.
  - left. reflexivity.
Qed.

Local Lemma scalar_observed_xret_matched_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info sret retired :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = scalar_return_raw sret ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (xret_result retired, info))) ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (xret_outcome sret retired) ->
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists txns tlb ic fetched tf,
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret)) tlb ic)
      (ST.F_Base (scalar_return_raw sret)) tlb fetched tf /\
    Forall scalar_ram_load_store_success txns.
Proof.
  intros mem initial sampled Hinvariant Hactual Hcompressed Hbits Htyped Hlabel.
  pose proof Hinvariant as (_ & _ & Hboundary).
  destruct retired.
  - destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches initial_ram disk sectors
      sys h s step_no waiting final final_mem trace info (scalar_return_raw sret)
      Hinvariant Hactual Hlabel Htyped Hcompressed Hbits)
      as (Hwait & txns & tlb & ic & fetched & tf & Hmatching & Htrace).
    pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
      Hboundary Hwait Hactual Hlabel) as Hnone.
    rewrite scalar_return_decode_source in Hmatching.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists txns, tlb, ic, fetched, tf. exact (conj Hmatching Htrace).
  - destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
      sys h s step_no waiting final final_mem trace (exception_code ExcIllegalInstr) (xret_tval sret)
      Hinvariant Hactual Hlabel)
      as (Hwait & observed & executed & ti & td & ta & txns & source & result & tlb & fetched & tf
        & _ & _ & Hdispatch & Hrun & Hobserved & _ & Htrace & Hmatching).
    pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
      _ s mem waiting final final_mem trace waiting final final_mem trace Hactual Hactual
      _ _ Hobserved Htyped) as Hselected.
    assert (Hstep : observed = ST.Step_Execute (ST.Illegal_Instruction tt, info))
      by exact (f_equal smo_raw_step Hselected).
    subst observed.
    pose proof Hmatching as (_ & _ & Hagree & Hfetch & _).
    pose proof (sail_scalar_run_hart_active_fetch_origin board step_no sampled mem fetched mem
      result td tf executed ta (ST.Step_Execute (ST.Illegal_Instruction tt, info))
      Hdispatch Hfetch Hrun Hcompressed) as Hbase.
    rewrite Hbits in Hbase. subst result.
    assert (Hexact : exists ic, source = FetchOk 4 (scalar_return_raw sret) (decode32 (scalar_return_raw sret)) tlb ic).
    { inversion Hagree; subst. eauto. }
    destruct Hexact as [ic ->]. rewrite scalar_return_decode_source in Hmatching.
    pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
      sys h s Hboundary ltac:(now exists td)) as Hnone.
    split; [exact Hwait|]. split; [exact Hnone|].
    exists txns, tlb, ic, fetched, tf. exact (conj Hmatching Htrace).
Qed.

Local Lemma scalar_xret_illegal_active board_cfg mem h sampled fetched step_no sret td tf :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h body -> scalar_source_xret_illegal h sret ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = (MachineWord.N_to_word 1 0) ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base (scalar_return_raw sret)) (fetched, mem) tf ->
  exists info ta, ST.instr_info_instbits info = scalar_return_raw sret /\
    sail_run effects (Sail.run_hart_active step_no) (sampled, mem)
      (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) ta.
Proof.
  intros effects body Hbody Hbad Hlanding Hdispatch Hfetch.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode (scalar_return_raw sret))
    (fetched, mem) (scalar_return_sail_instruction sret) (fetched, mem) []).
  { rewrite scalar_return_decode_sail. constructor. }
  destruct (ScalarAccessBoardExactPmaObservedIllegalXret.scalar_xret_illegal_execute
    board_cfg mem h body sret Hbody Hbad) as [te Hbodyrun].
  destruct (sail_run_hart_active_scalar_base effects
    ltac:(intros T e [regs ram]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no (scalar_return_raw sret)
    (scalar_return_sail_instruction sret) false td [] tf [] te
    (outcome := ST.Illegal_Instruction tt)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hbodyrun) as [ta Hactive].
  exists (active_base_instruction_info sampled (scalar_return_raw sret) (scalar_return_sail_instruction sret) false), ta.
  split; [|exact Hactive].
  change (@Sail.zero_extend' 32 32 (scalar_return_raw sret) = (scalar_return_raw sret)).
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Definition scalar_exact_board_observed_xret_partition_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info sret retired,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (xret_result retired, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = scalar_return_raw sret.

Theorem scalar_exact_board_observed_xret_partition_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_xret_partition_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & sret & retired & Htyped & Hcompressed & Hbits).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hlabel : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace (xret_outcome sret retired)).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (xret_result retired, info))).
    split; [exact Htyped|]. destruct retired; [reflexivity|].
    change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) = Some (xret_outcome sret false)).
    rewrite Hbits; exact (f_equal (@Some HartOutcome)
      (eq_trans (f_equal sail_exception_outcome (scalar_illegal_instr_exception_context (scalar_return_raw sret)))
        (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt) (xret_tval sret)
          ScalarIllegalInstr))). }
  destruct (scalar_observed_xret_matched_fetch initial_ram disk sectors sys h s (input_step_no i)
    waiting final final_mem trace info sret retired Hinvariant Hrun Hcompressed Hbits
    ltac:(now rewrite Hactive) Hlabel)
    as (Hwait & Hnone & txns & tlb & ic & fetched & tf & Hmatching & Htrace).
  destruct Hinvariant as (Hreach & Hcache & Hboundary).
  pose proof Hmatching as (Hfetch_source & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret))
    tlb ic (sys_ram sys) ltac:(lia) Hcache Hfetch_source Hbus) as [Hicache _].
  assert (Hinvariant_from_frame : forall sys' h',
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final ->
    R_scalar_exact_board_boundary 0x80000000 sys' h' final ->
    icache_byte_matches_ram (sys_ram sys') (hart_icache h') ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final).
  { intros sys' h' Hclock Hboundary' Hicache'. split.
    - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
      exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
        (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
    - exact (conj Hicache' Hboundary'). }
  destruct (scalar_observed_xret_permission_partition h s sret
    (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as [Hpermitted | Hbad].
  - pose proof (ScalarAccessBoardExactPmaXret.scalar_exact_board_xret_permission_reflect h s sret
      (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hpermitted) as Hallowed.
    pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
    destruct (reachable_hart_return_csrs board ActualResetRHart.reset_pc
      nil initial_ram disk sectors sys 0%nat h Hprofile (scalar_exact_boundary_hart0 _ _ _ _ Hboundary))
      as (Hmpp & Hmpv & HU & HS & Hsd & Hmepc & Hsepc).
    destruct (scalar_exact_board_xret_from_matched_fetch_with_controls 0x80000000 sys h s (input_step_no i)
      sret tlb ic txns fetched tf Hboundary Hwait Hnone Hfetch_source Hbus Htrace
      (conj Hfetch (conj Hfetched_cache Hframe))
      ltac:(intros ->; exact (conj Hallowed (conj Hmpp (conj Hmpv (conj HU (conj Hsd Hmepc))))))
      ltac:(intros ->; exact (conj Hallowed (conj HS (conj Hsd Hsepc)))))
      as (expected & expected_trace & Hsource & Hrun' & Hlabel' & _ & Hclock & Hboundary' & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun')
      as (Hwaiting & Hend & Hmem & Htrace_eq).
    subst waiting expected expected_trace.
    assert (Hretire : retired = true).
    { destruct retired; [reflexivity|]. exfalso.
      pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hlabel Hlabel') as Heq.
      discriminate Heq. }
    subst retired.
    set (returned := scalar_return_hart (set_icache (set_tlb h tlb) ic) sret).
    set (h' := set_csr returned (bump_counters true (hart_csr returned))).
    exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
      (mkHartMacroObservation HRetired txns).
    split; [exact Hmem|]. constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) false trace HRetired). now rewrite Hexit.
    + exact Hclock.
    + eapply Hinvariant_from_frame; [exact Hclock|exact Hboundary'|].
      unfold h', returned, scalar_return_hart. destruct sret; exact Hicache.
    + exact Hcontrols.
  - destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
      as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
    destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s (input_step_no i)
      4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret))
      (ST.F_Base (scalar_return_raw sret)) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatching
      ltac:(intros td Hbody _ Hlanding Hdispatch Hcanonical;
        exact (scalar_xret_illegal_active board (board_memory sys) (set_icache (set_tlb h tlb) ic)
          (sample_retirement_state (sail_mip_before_callback s)) fetched (input_step_no i)
          sret td tf Hbody Hbad Hlanding Hdispatch Hcanonical))
      ltac:(intro Hf; eapply StepUsing_XRetFault; [eassumption|eassumption|exact Hf|];
        destruct sret; [right|left]; exact (conj eq_refl Hbad))
      Htrace Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
      as (expected & expected_trace & Hsource & Hrun' & Hlabel' & Hclock & Hboundary' & Hcontrols).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun')
      as (Hwaiting & Hend & Hmem & Htrace_eq).
    subst waiting expected expected_trace.
    assert (Hillegal : retired = false).
    { destruct retired; [|reflexivity]. exfalso.
      pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hlabel Hlabel') as Heq.
      discriminate Heq. }
    subst retired.
    set (htrap := apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) (xret_tval sret)).
    exists (scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))), htrap,
      (mkHartMacroObservation (xret_outcome sret false) txns).
    split; [exact Hmem|]. constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s (board_memory sys) false trace (xret_outcome sret false)). now rewrite Hexit.
    + exact Hclock.
    + eapply Hinvariant_from_frame; [exact Hclock|exact Hboundary'|].
      change (icache_byte_matches_ram (sys_ram sys)
        (hart_icache (apply_trap (set_icache (set_tlb h tlb) ic) false
          (exception_code ExcIllegalInstr) (xret_tval sret)))).
      unfold apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
    + exact Hcontrols.
Qed.
