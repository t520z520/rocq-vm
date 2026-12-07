(** * Replay the actual base WFI illegal-instruction trap in User mode *)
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
  WfiEquiv WfiEquiv_ActiveBody ICacheBoundary
  ScalarAccessActiveFetchInstructionBits ScalarAccessActiveBaseInversion
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaIllegal ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessPmaRangeComposition ScalarAccessSourceBoardMacro ScalarAccessBoardControls
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_wfi_execute_result board_cfg mem h body :
  R_hart h body ->
  exists tr, sail_run (sail_scalar_physical_effects board_cfg) (Sail.execute (ST.WFI tt))
    (body, mem)
    (match hart_priv h with
     | PrivU => ST.Illegal_Instruction tt
     | PrivS | PrivM => ST.Enter_Wait ST.WAIT_WFI
     end) (body, mem) tr.
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege _ _ Hrelated) as Hlookup.
  change (ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h)) in Hlookup.
  destruct (hart_priv h) eqn:Hpriv; simpl in Hlookup |- *.
  - change (exists tr, sail_run (sail_scalar_physical_effects board_cfg) (Sail.execute_WFI tt)
      (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr).
    unfold Sail.execute_WFI.
    change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = ST.User) in Hlookup.
    eexists. econstructor; [reflexivity|]. cbn beta. rewrite Hlookup. constructor.
  - destruct (sail_execute_WFI_supervisor_runs reject_effects body Hlookup) as [tr Hrun].
    exists tr. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board_cfg mem _ _ _ _ _ _ Hrun).
  - destruct (sail_execute_WFI_machine_runs reject_effects body Hlookup) as [tr Hrun].
    exists tr. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board_cfg mem _ _ _ _ _ _ Hrun).
Qed.

Local Lemma scalar_observed_wfi_illegal_execution board_cfg step_no h sampled mem
    fetched t_dispatch t_fetch active_final t_active info :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h fetched ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) t_fetch ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active ->
  hart_priv h = PrivU /\ active_final = (body, mem).
Proof.
  intros effects body Hfetched Hdispatch Hfetch Hactive.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode wfi_base_word)
    (fetched, mem) (ST.WFI tt) (fetched, mem) []).
  { rewrite sail_decode_wfi_base_word. constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board_cfg step_no sampled mem
    fetched mem fetched mem wfi_base_word (ST.WFI tt) false t_dispatch [] t_fetch []
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active
    Hdispatch Hreenter Hfetch Hdecode (R_hart_no_landing_pad _ _ Hfetched) Hactive)
    as (executed & result & te & Hexecute & Htail).
  assert (Hbody : R_hart h body) by now apply R_hart_put_sail_nextpc.
  destruct (scalar_wfi_execute_result board_cfg mem h body Hbody) as [tr Hexpected].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hexpected) as (-> & -> & _).
  destruct (hart_priv h) eqn:Hpriv; simpl in Htail; destruct Htail as [Hresult Hfinal];
    try discriminate Hresult.
  now split.
Qed.

Theorem scalar_exact_board_reachable_observed_user_wfi_trap_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 wfi_base_word in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = wfi_base_word ->
  waiting = false /\ hart_priv h = PrivU /\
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
  intros mem initial tval ctx outcome Hinvariant Hactual Htyped Hbits.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx).
  { rewrite Hbits. exact (scalar_illegal_instr_exception_context wfi_base_word). }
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
  assert (Hbase : result = ST.F_Base wfi_base_word).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & _ & Hword)].
    - rewrite Hbits in Hword. now rewrite Hword.
    - exfalso. rewrite Hbits in Hword.
      apply (f_equal (fun word : word32 => bv_unsigned word)) in Hword.
      change (bv_unsigned wfi_base_word = bv_unsigned (bv_zero_extend 32 half)) in Hword.
      rewrite bv_zero_extend_unsigned in Hword by (change (16 <= 32)%N; lia).
      change (0x10500073 = bv_unsigned half) in Hword.
      pose proof (bv_unsigned_in_range 16 half) as Hrange.
      change (0 <= bv_unsigned half < 65536) in Hrange. lia. }
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 wfi_base_word (decode32 wfi_base_word) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  assert (Hdecode : decode32 wfi_base_word = Some I_WFI) by (vm_compute; reflexivity).
  rewrite Hdecode in Hmatch, Hsource.
  assert (Hfetch_hart : R_hart h fetched).
  { pose proof Hmatch as (_ & _ & _ & _ & _ & _ & Hframe).
    pose proof (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
      as (_ & _ & _ & Hsampled & _ & _ & _ & _).
    exact (R_hart_frame_tlb _ _ _ Hsampled Hframe). }
  destruct (scalar_observed_wfi_illegal_execution board step_no h sampled mem fetched td tf
    executed ta info Hfetch_hart Hdispatch Hfetch Hrun) as (Hpriv & ->).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 wfi_base_word (Some I_WFI) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 wfi_base_word
    (Some I_WFI) (ST.F_Base wfi_base_word) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros; exists info, ta; exact (conj Hbits Hrun))
    ltac:(intro Hf; eapply StepUsing_WFIFault; eassumption)
    Htrace Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
    as (paired_final & paired_trace & Hsource_macro & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & Htrace_eq).
  subst paired_final paired_trace.
  split; [exact Hwaiting|]. split; [exact Hpriv|]. split; [exact Hcontext|].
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

Theorem scalar_exact_board_reachable_observed_user_wfi_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 wfi_base_word in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = wfi_base_word ->
  waiting = false /\ hart_priv h = PrivU /\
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
    final_mem = board_memory sys'.
Proof.
  intros mem initial tval ctx outcome Hinvariant Hactual Htyped Hbits.
  destruct (scalar_exact_board_reachable_observed_user_wfi_trap_with_controls
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    Hinvariant Hactual Htyped Hbits)
    as (Hwaiting & Hpriv & Hcontext & Hlabel & txns & tlb & ic
      & Hsource & Hclock & Hnext & Hmem & _).
  split; [exact Hwaiting|]. split; [exact Hpriv|]. split; [exact Hcontext|].
  split; [exact Hlabel|].
  exists txns, tlb, ic. exact (conj Hsource (conj Hclock (conj Hnext Hmem))).
Qed.

Definition scalar_exact_board_observed_user_wfi_trap_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_instbits info = wfi_base_word.

Theorem scalar_exact_board_observed_user_wfi_trap_input_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_user_wfi_trap_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros (Hinvariant & Hpmm) (Hexit & Htick & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual) as (info & Htyped & Hbits).
  rewrite Hexit, Htick in Hactual. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_user_wfi_trap_with_controls
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    Hinvariant Hactual Htyped Hbits)
    as (_ & _ & _ & _ & txns & tlb & ic & _ & [[Hschedule _ _] _] & Hnext & Hmem & Hcontrols).
  pose proof (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm) as Hpmm'.
  do 2 eexists. exact (conj Hschedule (conj (conj Hnext Hpmm') Hmem)).
Qed.
