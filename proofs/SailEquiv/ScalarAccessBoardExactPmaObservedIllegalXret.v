(** * Replay typed illegal base MRET and SRET traps *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule HartStateEquiv
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro TrapEquivProjection SailIrqUpdate IrqEquivUpdateFull
  PrivEquiv_MretSret MachineRegisterEquiv ScalarAccessBoardReturn ICacheBoundary
  ScalarAccessActiveFetchInstructionBits ScalarAccessActiveBaseInversion
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaIllegal ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessPmaRangeComposition ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaRamOutcomeSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_source_xret_illegal (h : HartState) (sret : bool) : Prop :=
  if sret then
    hart_priv h = PrivU \/
    (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = true)
  else hart_priv h <> PrivM.

Definition scalar_observed_xret_illegal_permitted s (sret : bool) : Prop :=
  let priv := ST.register_lookup sail_priv_reg s in
  if sret then
    priv = ST.User \/ (priv = ST.Supervisor /\
      bv_bit (ST.register_lookup PrivEquiv_MretSret.mstatus_reg s) mstatus_TSR_bit = true)
  else priv <> ST.Machine.

Lemma scalar_observed_xret_illegal_permitted_agrees h s sret :
  R_hart h s ->
  (scalar_observed_xret_illegal_permitted s sret <-> scalar_source_xret_illegal h sret).
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege _ _ Hrelated) as Hlookup.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hlookup.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrelated)) as Hstatus.
  change (ST.register_lookup PrivEquiv_MretSret.mstatus_reg s = csr_mstatus (hart_csr h)) in Hstatus.
  unfold scalar_observed_xret_illegal_permitted, scalar_source_xret_illegal.
  rewrite Hlookup, Hstatus. destruct sret, (hart_priv h); simpl; intuition congruence.
Qed.

Local Lemma scalar_xret_illegal_execute board_cfg mem h body sret :
  R_hart h body -> scalar_source_xret_illegal h sret ->
  exists tr, sail_run (sail_scalar_physical_effects board_cfg)
    (Sail.execute (scalar_return_sail_instruction sret))
    (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr.
Proof.
  intros Hbody Hbad.
  pose proof (proj2 (scalar_observed_xret_illegal_permitted_agrees h body sret Hbody) Hbad) as Hguard.
  destruct sret.
  - destruct (sail_execute_SRET_illegal body Hguard) as [tr Hrun].
    exists tr. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board_cfg mem _ _ _ _ _ _ Hrun).
  - destruct (sail_execute_MRET_illegal body Hguard) as [tr Hrun].
    exists tr. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board_cfg mem _ _ _ _ _ _ Hrun).
Qed.

Local Lemma scalar_observed_xret_illegal_execution board_cfg step_no h sampled mem
    fetched t_dispatch t_fetch active_final t_active info sret :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h fetched -> scalar_source_xret_illegal h sret ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base (scalar_return_raw sret)) (fetched, mem) t_fetch ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active ->
  active_final = (body, mem).
Proof.
  intros effects body Hfetched Hbad Hdispatch Hfetch Hactive.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode (scalar_return_raw sret))
    (fetched, mem) (scalar_return_sail_instruction sret) (fetched, mem) []).
  { rewrite scalar_return_decode_sail. constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board_cfg step_no sampled mem
    fetched mem fetched mem (scalar_return_raw sret) (scalar_return_sail_instruction sret) false t_dispatch [] t_fetch []
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active
    Hdispatch Hreenter Hfetch Hdecode (R_hart_no_landing_pad _ _ Hfetched) Hactive)
    as (executed & result & te & Hexecute & Htail).
  assert (Hbody : R_hart h body) by now apply R_hart_put_sail_nextpc.
  destruct (scalar_xret_illegal_execute board_cfg mem h body sret Hbody Hbad) as [tr Hexpected].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hexpected) as (-> & -> & _).
  exact (proj2 Htail).
Qed.

Theorem scalar_exact_board_reachable_observed_illegal_xret `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info sret :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 (scalar_return_raw sret) in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = (scalar_return_raw sret) ->
  scalar_source_xret_illegal h sret ->
  waiting = false /\
  Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome /\
  exists txns tlb ic,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) tval in
    let sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation outcome txns) htrap (sys_ram sys) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' htrap final /\
    final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros mem initial tval ctx outcome Hinvariant Hactual Htyped Hbits Hbad.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx).
  { rewrite Hbits. exact (scalar_illegal_instr_exception_context (scalar_return_raw sret)). }
  assert (Hlabel : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) = Some outcome).
    f_equal. rewrite Hcontext.
    exact (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt) tval ScalarIllegalInstr). }
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace (exception_code ExcIllegalInstr) tval
    Hinvariant Hactual Hlabel)
    as (Hwait & observed & executed & t_irq & td & ta & txns & source & result & tlb & fetched & tf
      & _ & _ & Hdispatch & Hrun & Hobserved & _ & Htrace & Hmatch).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true)
    _ s mem waiting final final_mem trace waiting final final_mem trace Hactual Hactual
    _ _ Hobserved Htyped) as Hselected.
  assert (Hstep : observed = ST.Step_Execute (ST.Illegal_Instruction tt, info))
    by exact (f_equal smo_raw_step Hselected).
  subst observed.
  destruct Hinvariant as (Hreach & Hcache & Hboundary).
  pose proof Hmatch as (Hsource & Hbus & Hagree & Hfetch & Hrelated & _).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  pose proof (sail_scalar_run_hart_active_fetch_bits board step_no sampled mem fetched mem
    result td tf executed ta (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    Hdispatch Hfetch Hrun) as Horigin.
  assert (Hbase : result = ST.F_Base (scalar_return_raw sret)).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & _ & Hword)].
    - rewrite Hbits in Hword. now rewrite Hword.
    - exfalso. rewrite Hbits in Hword.
      apply (f_equal (fun word : word32 => bv_unsigned word)) in Hword.
      change (bv_unsigned (scalar_return_raw sret) = bv_unsigned (bv_zero_extend 32 half)) in Hword.
      rewrite bv_zero_extend_unsigned in Hword by (change (16 <= 32)%N; lia).
      pose proof (bv_unsigned_in_range 16 half) as Hrange.
      change (0 <= bv_unsigned half < 65536) in Hrange.
      destruct sret; [change (0x10200073 = bv_unsigned half) in Hword|
        change (0x30200073 = bv_unsigned half) in Hword]; lia. }
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 (scalar_return_raw sret) (decode32 (scalar_return_raw sret)) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  rewrite scalar_return_decode_source in Hmatch, Hsource.
  assert (Hfetch_hart : R_hart h fetched).
  { pose proof Hmatch as (_ & _ & _ & _ & _ & _ & Hframe).
    pose proof (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
      as (_ & _ & _ & Hsampled & _ & _ & _ & _).
    exact (R_hart_frame_tlb _ _ _ Hsampled Hframe). }
  pose proof (scalar_observed_xret_illegal_execution board step_no h sampled mem fetched td tf
    executed ta info sret Hfetch_hart Hbad Hdispatch Hfetch Hrun) as Hexecuted.
  subst executed.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret)) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 (scalar_return_raw sret)
    (Some (scalar_return_source_instruction sret)) (ST.F_Base (scalar_return_raw sret)) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros; exists info, ta; exact (conj Hbits Hrun))
    ltac:(intro Hf; eapply StepUsing_XRetFault; [eassumption|eassumption|exact Hf|];
      destruct sret; [right|left]; exact (conj eq_refl Hbad))
    Htrace Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
    as (paired_final & paired_trace & Hsource_macro & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & Htrace_eq).
  subst paired_final paired_trace.
  split; [exact Hwaiting|]. split; [exact Hcontext|].
  split; [exact Hlabel|].
  exists txns, tlb, ic. split; [exact Hsource_macro|]. split; [exact Hclock|].
  split; [|exact (conj Hmem Hcontrols)].
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    change (icache_byte_matches_ram (sys_ram sys)
      (hart_icache (apply_trap (set_icache (set_tlb h tlb) ic) false
        (exception_code ExcIllegalInstr) tval))).
    unfold apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.

Definition scalar_exact_board_observed_illegal_xret_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info sret,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_instbits info = scalar_return_raw sret /\
      scalar_observed_xret_illegal_permitted s sret.

Theorem scalar_exact_board_observed_illegal_xret_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_illegal_xret_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & sret & Htyped & Hbits & Hguard).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (proj1 (scalar_observed_xret_illegal_permitted_agrees h s sret
    (scalar_exact_boundary_hart _ _ _ _ Hboundary)) Hguard) as Hbad.
  destruct (scalar_exact_board_reachable_observed_illegal_xret initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info sret
    Hinvariant Hrun Htyped Hbits Hbad) as (_ & _ & Hlabel & txns & tlb & ic &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 (scalar_return_raw sret))) txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 (scalar_return_raw sret)))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
