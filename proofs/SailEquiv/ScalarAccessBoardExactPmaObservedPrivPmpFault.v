(** * Replay typed PMP CSR operations rejected by privilege *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM Interface.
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
  ScalarAccessBoardExactPmaRamOutcomeSchedule CsrEquiv_SupervisorVecSatp
  ScalarAccessPrivPmpDenied ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessCsrDecodeComplete CsrComposition CsrExecCore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_observed_priv_pmp_denied s target : Prop :=
  ST.register_lookup SailPostlude.sail_priv_reg s <> ST.Machine /\
  match target with
  | PrivPmpCfg _ => True
  | PrivPmpAddr index => (index < 16)%nat
  end.

Lemma scalar_observed_priv_pmp_denied_related h s target :
  R_hart h s -> scalar_observed_priv_pmp_denied s target ->
  scalar_priv_pmp_denied target (hart_priv h).
Proof.
  intros Hrel [Hdenied Htarget]. split; [|exact Htarget].
  intro Hmachine. apply Hdenied.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  unfold R_privilege in Hpriv.
  now rewrite Hpriv, Hmachine.
Qed.

Local Lemma scalar_observed_priv_pmp_illegal_execution board_cfg step_no h sampled mem
    fetched t_dispatch t_fetch active_final t_active info target operand rd immediate op :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h fetched ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base (scalar_priv_pmp_word target operand rd immediate op)) (fetched, mem) t_fetch ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active ->
  active_final = (body, mem).
Proof.
  intros effects body Hfetched Hdenied Hdispatch Hfetch Hactive.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode (scalar_priv_pmp_word target operand rd immediate op))
    (fetched, mem) (scalar_priv_pmp_insn target operand rd immediate op) (fetched, mem) []).
  { rewrite sail_decode_priv_pmp_exact. constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board_cfg step_no sampled mem
    fetched mem fetched mem (scalar_priv_pmp_word target operand rd immediate op) (scalar_priv_pmp_insn target operand rd immediate op) false t_dispatch [] t_fetch []
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active
    Hdispatch Hreenter Hfetch Hdecode (R_hart_no_landing_pad _ _ Hfetched) Hactive)
    as (executed & result & te & Hexecute & Htail).
  assert (Hbody : R_hart h body) by now apply R_hart_put_sail_nextpc.
  destruct (sail_execute_priv_pmp_denied_physical board_cfg mem body h target operand rd immediate op Hbody Hdenied) as [tr Hexpected].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hexpected) as (-> & -> & _).
  exact (proj2 Htail).
Qed.

Theorem scalar_exact_board_reachable_observed_illegal_priv_pmp_with_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info target operand rd immediate op :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 (scalar_priv_pmp_word target operand rd immediate op) in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = (scalar_priv_pmp_word target operand rd immediate op) ->
  ST.instr_info_compressed info = false ->
  scalar_priv_pmp_denied target (hart_priv h) ->
  waiting = false /\
  Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
    (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome /\
  exists txns tlb ic,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) tval in
    let sys' := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys)) in
    ((exists result, fetch_instr_direct cfg h txns result) /\
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation outcome txns) htrap (sys_ram sys) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' htrap final /\
    final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros mem initial tval ctx outcome Hinvariant Hactual Htyped Hbits Hcompressed Hdenied.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx).
  { rewrite Hbits. exact (scalar_illegal_instr_exception_context (scalar_priv_pmp_word target operand rd immediate op)). }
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
  assert (Hbase : result = ST.F_Base (scalar_priv_pmp_word target operand rd immediate op)).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & Hcompressed_rvc & Hword)].
    - rewrite Hbits in Hword. now rewrite Hword.
    - rewrite Hcompressed in Hcompressed_rvc. discriminate. }
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 (scalar_priv_pmp_word target operand rd immediate op) (decode32 (scalar_priv_pmp_word target operand rd immediate op)) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  assert (Hdecode : decode32 (scalar_priv_pmp_word target operand rd immediate op) =
    Some (scalar_priv_pmp_source_insn target operand rd immediate op)).
  { apply (proj2 (scalar_priv_pmp_decode_iff _ _ _ _ _ _)). reflexivity. }
  rewrite Hdecode in Hmatch, Hsource.
  assert (Hfetch_hart : R_hart h fetched).
  { pose proof Hmatch as (_ & _ & _ & _ & _ & _ & Hframe).
    pose proof (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
      as (_ & _ & _ & Hsampled & _ & _ & _ & _).
    exact (R_hart_frame_tlb _ _ _ Hsampled Hframe). }
  pose proof (scalar_observed_priv_pmp_illegal_execution board step_no h sampled mem fetched td tf
    executed ta info target operand rd immediate op Hfetch_hart Hdenied Hdispatch Hfetch Hrun) as Hexecuted.
  subst executed.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_priv_pmp_word target operand rd immediate op) (Some (scalar_priv_pmp_source_insn target operand rd immediate op)) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 (scalar_priv_pmp_word target operand rd immediate op)
    (Some (scalar_priv_pmp_source_insn target operand rd immediate op)) (ST.F_Base (scalar_priv_pmp_word target operand rd immediate op)) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros; exists info, ta; exact (conj Hbits Hrun))
    (scalar_priv_pmp_source_traps cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h txns (scalar_priv_pmp_word target operand rd immediate op)
      tlb ic target operand rd immediate op Hdenied Hwait Hnone)
    Htrace Hepc Hsd (fun _ => Hmachine) (Hvec (exception_code ExcIllegalInstr)))
    as (paired_final & paired_trace & Hsource_macro & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & Htrace_eq).
  subst paired_final paired_trace.
  split; [exact Hwaiting|]. split; [exact Hcontext|].
  split; [exact Hlabel|].
  exists txns, tlb, ic.
  split.
  { split; [eexists; exact Hsource|exact Hbus]. }
  split; [exact Hsource_macro|]. split; [exact Hclock|].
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

Theorem scalar_exact_board_reachable_observed_illegal_priv_pmp `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info target operand rd immediate op :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 (scalar_priv_pmp_word target operand rd immediate op) in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = (scalar_priv_pmp_word target operand rd immediate op) ->
  ST.instr_info_compressed info = false ->
  scalar_priv_pmp_denied target (hart_priv h) ->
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
  intros mem initial tval ctx outcome
    Hinvariant Hactual Htyped Hbits Hcompressed Hdenied.
  destruct (scalar_exact_board_reachable_observed_illegal_priv_pmp_with_fetch
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info target operand rd immediate op
    Hinvariant Hactual Htyped Hbits Hcompressed Hdenied)
    as (Hwaiting & Hcontext & Hlabel & txns & tlb & ic & _ & Hround).
  split; [exact Hwaiting|].
  split; [exact Hcontext|].
  split; [exact Hlabel|].
  exists txns, tlb, ic. exact Hround.
Qed.

Definition scalar_exact_board_observed_illegal_priv_pmp_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info target operand rd immediate op,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = scalar_priv_pmp_word target operand rd immediate op /\
      scalar_observed_priv_pmp_denied s target.

Theorem scalar_exact_board_observed_illegal_priv_pmp_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_illegal_priv_pmp_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & target & operand & rd & immediate & op & Htyped & Hcompressed & Hbits & Hgate).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_observed_priv_pmp_denied_related h s target
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hgate) as Hdenied.
  destruct (scalar_exact_board_reachable_observed_illegal_priv_pmp initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info target operand rd immediate op
    Hinvariant Hrun Htyped Hbits Hcompressed Hdenied) as (_ & _ & Hlabel & txns & tlb & ic &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 (scalar_priv_pmp_word target operand rd immediate op))) txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 (scalar_priv_pmp_word target operand rd immediate op)))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
