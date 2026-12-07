(** * Replay an actual SFENCE.VMA denied by privilege or TVM *)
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
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro TrapEquivProjection SailIrqUpdate IrqEquivUpdateFull
  MachineRegisterEquiv ICacheBoundary Sv39EquivSfenceExec
  ScalarAccessBoardSfenceSelected ScalarAccessBoardExactPmaSfenceSelectedReplay
  EcallEbreakEquiv_CDecode IrqEquivTimerProfile ScalarAccessActiveLoad ActiveOpImm
  ScalarAccessActiveFetchInstructionBits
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

Definition scalar_source_sfence_denied (h : HartState) : Prop :=
  hart_priv h = PrivU \/
  (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = true).

Definition scalar_observed_sfence_denied s : Prop :=
  let priv := ST.register_lookup sail_priv_reg s in
  priv = ST.User \/ (priv = ST.Supervisor /\
    bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) mstatus_TVM_bit = true).

Lemma scalar_observed_sfence_denied_agrees h s : R_hart h s ->
  (scalar_observed_sfence_denied s <-> scalar_source_sfence_denied h).
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege _ _ Hrelated) as Hlookup.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hlookup.
  unfold scalar_observed_sfence_denied, scalar_source_sfence_denied.
  rewrite Hlookup, (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrelated)).
  destruct (hart_priv h); simpl; intuition congruence.
Qed.

Local Lemma scalar_sfence_denied_execute board_cfg mem h body rs1 rs2 :
  R_hart h body -> scalar_source_sfence_denied h ->
  exists tr, sail_run (sail_scalar_physical_effects board_cfg)
    (Sail.execute (scalar_sfence_selected_sail rs1 rs2))
    (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr.
Proof.
  intros Hbody Hbad.
  destruct (sail_execute_sfence_vma_privilege_denied h body rs1 rs2 Hbody Hbad) as [tr Hrun].
  exists tr. eapply (sail_run_embed sfence_handler (sail_scalar_physical_effects board_cfg)
    (fun regs => (regs, mem))); [|exact Hrun].
  intros T oc sr value sr' Hstep.
  destruct oc; cbn [sfence_handler reject_effects] in Hstep; try discriminate.
  - inversion Hstep. reflexivity.
  - destruct (ST.register_beq reg sail_tlb_reg); inversion Hstep. reflexivity.
  - inversion Hstep. reflexivity.
Qed.

Local Lemma scalar_denied_sfence_active board_cfg mem h sampled fetched step_no raw rs1 rs2 td tf :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h body -> scalar_source_sfence_denied h ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = (MachineWord.N_to_word 1 0) ->
  (exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched (scalar_sfence_selected_sail rs1 rs2) fetched trace) ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  exists info ta, ST.instr_info_instbits info = raw /\
    sail_run effects (Sail.run_hart_active step_no) (sampled, mem)
      (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) ta.
Proof.
  intros effects body Hbody Hbad Hlanding [tdecode Hsmall] Hdispatch Hfetch.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board_cfg mem _ _ _ _ _ _ Hsmall) as Hdecode.
  destruct (scalar_sfence_denied_execute board_cfg mem h body rs1 rs2 Hbody Hbad) as [te Hbodyrun].
  destruct (sail_run_hart_active_scalar_base effects
    ltac:(intros T e [regs ram]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw
    (scalar_sfence_selected_sail rs1 rs2) false td [] tf tdecode te
    (outcome := ST.Illegal_Instruction tt)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hbodyrun) as [ta Hactive].
  exists (active_base_instruction_info sampled raw (scalar_sfence_selected_sail rs1 rs2) false), ta.
  split; [|exact Hactive].
  change (@Sail.zero_extend' 32 32 raw = raw).
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Theorem scalar_exact_board_reachable_observed_denied_sfence `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rs2 :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let raw := ST.instr_info_instbits info in
  let tval := zext64 raw in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_compressed info = false ->
  scalar_exact_board_sfence_decoded s raw rs1 rs2 ->
  scalar_source_sfence_denied h ->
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
  intros mem initial raw tval ctx outcome Hinvariant Hactual Htyped Hcompressed Hdecoders Hbad.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx).
  { exact (scalar_illegal_instr_exception_context raw). }
  assert (Hlabel : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace outcome).
  { eexists. split; [exact Htyped|].
    change (Some (sail_exception_outcome (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)))) = Some outcome).
    exact (f_equal (@Some HartOutcome)
      (eq_trans (f_equal sail_exception_outcome Hcontext)
        (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt) tval ScalarIllegalInstr))). }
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
  pose proof (sail_scalar_run_hart_active_fetch_origin board step_no sampled mem fetched mem
    result td tf executed ta (ST.Step_Execute (ST.Illegal_Instruction tt, info))
    Hdispatch Hfetch Hrun Hcompressed) as Hbase.
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 raw (decode32 raw) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  destruct Hdecoders as (Hsource_decode & decoder & tdecode & Hmisa & Hdecode & Hreads).
  assert (Hdecode_on_misa : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (scalar_sfence_selected_sail rs1 rs2) sd trace).
  { intros sd Hsame. exists tdecode.
    eapply replay_register_reads; [exact Hdecode|].
    eapply Forall_impl; [|exact Hreads].
    intros [T event answer] Hevent.
    destruct event; cbn [scalar_sfence_decoder_read read_event_agrees] in *; try contradiction.
    now rewrite Hevent, Hmisa, Hsame. }
  rewrite Hsource_decode in Hmatch, Hsource.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_initial.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (I_SFenceVMA rs1 rs2)) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 raw
    (Some (I_SFenceVMA rs1 rs2)) (ST.F_Base raw) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros tdispatch Hbody Hmisa_fetched Hlanding Hdispatch_run Hfetch_run;
      exact (scalar_denied_sfence_active board mem (set_icache (set_tlb h tlb) ic) sampled fetched step_no
        raw rs1 rs2 tdispatch tf Hbody Hbad Hlanding
        (Hdecode_on_misa fetched (eq_trans Hmisa_fetched (eq_sym Hmisa_initial))) Hdispatch_run Hfetch_run))
    ltac:(intro Hf; eapply StepUsing_SFenceVMAFault; eassumption)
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

Definition scalar_exact_board_observed_denied_sfence_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rs2,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_exact_board_sfence_decoded s (ST.instr_info_instbits info) rs1 rs2 /\
      scalar_observed_sfence_denied s.

Theorem scalar_exact_board_observed_denied_sfence_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_denied_sfence_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rs1 & rs2 & Htyped & Hcompressed & Hdecoders & Hguard).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (proj1 (scalar_observed_sfence_denied_agrees h s
    (scalar_exact_boundary_hart _ _ _ _ Hboundary)) Hguard) as Hbad.
  destruct (scalar_exact_board_reachable_observed_denied_sfence initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rs2
    Hinvariant Hrun Htyped Hcompressed Hdecoders Hbad) as (_ & _ & Hlabel & txns & tlb & ic &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 (ST.instr_info_instbits info))) txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 (ST.instr_info_instbits info)))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
