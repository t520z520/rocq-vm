(** * Replay an actual Machine-mode CSRRW mseccfg trap *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule HartStateEquiv
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro TrapEquivProjection SailIrqUpdate IrqEquivUpdateFull
  MachineRegisterEquiv ICacheBoundary CsrComposition ScalarAccessCsrDecodeComplete
  ScalarAccessBoardMachinePmmCsrExecute ScalarAccessBoardMachinePmmSourceCsrReject
  ScalarAccessBoardMachinePmmCsrDecode ScalarAccessActiveLoad ActiveOpImm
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

Local Definition mseccfg_address : csr_addr := Z_to_bv 12 0x747.
Local Definition mseccfg_csrrw_instruction rs1 rd :=
  ST.CSRReg (mseccfg_address, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW).

Local Lemma scalar_mseccfg_csrrw_illegal_active board_cfg mem h sampled fetched step_no raw rs1 rd td tf :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h body -> hart_priv h = PrivM ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = MachineWord.N_to_word 1 0 ->
  Sail.ext_decode raw = ST.returnM (mseccfg_csrrw_instruction rs1 rd) ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  exists info ta, ST.instr_info_instbits info = raw /\
    sail_run effects (Sail.run_hart_active step_no) (sampled, mem)
      (ST.Step_Execute (ST.Illegal_Instruction tt, info)) (body, mem) ta.
Proof.
  intros effects body Hbody Hmachine Hlanding Hdecode_shape Hdispatch Hfetch.
  pose proof (R_hart_privilege _ _ Hbody) as Hlookup.
  change (ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h)) in Hlookup.
  rewrite Hmachine in Hlookup.
  destruct (sail_execute_mseccfg_csrreg_machine_illegal reject_effects body rs1 rd ST.CSRRW Hlookup)
    as (te & Hsmall).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board_cfg mem _ _ _ _ _ _ Hsmall) as Hbodyrun.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
    (fetched, mem) (mseccfg_csrrw_instruction rs1 rd) (fetched, mem) []).
  { rewrite Hdecode_shape. constructor. }
  destruct (sail_run_hart_active_scalar_base effects
    ltac:(intros T e [regs ram]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no raw
    (mseccfg_csrrw_instruction rs1 rd) false td [] tf [] te
    (outcome := ST.Illegal_Instruction tt)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hbodyrun) as [ta Hactive].
  exists (active_base_instruction_info sampled raw (mseccfg_csrrw_instruction rs1 rd) false), ta.
  split; [|exact Hactive].
  change (@Sail.zero_extend' 32 32 raw = raw).
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Theorem scalar_exact_board_reachable_observed_mseccfg_csrrw_trap `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rs1 rd :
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
  decode32 raw = Some (I_CSRReg CsrRW rd rs1 mseccfg_address) ->
  hart_priv h = PrivM ->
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
  intros mem initial raw tval ctx outcome Hinvariant Hactual Htyped Hcompressed Hsource_decode Hmachine_priv.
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
  pose proof (scalar_decoded_csrreg_is_encoded raw mseccfg_address rs1 rd ST.CSRRW Hsource_decode) as Hraw.
  assert (Hdecode : Sail.ext_decode raw = ST.returnM (mseccfg_csrrw_instruction rs1 rd)).
  { rewrite Hraw. exact (sail_decode_mseccfg_csrrw_register rs1 rd). }
  rewrite Hsource_decode in Hmatch, Hsource.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (Some (I_CSRReg CsrRW rd rs1 mseccfg_address)) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 raw
    (Some (I_CSRReg CsrRW rd rs1 mseccfg_address)) (ST.F_Base raw) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros tdispatch Hbody _ Hlanding Hdispatch_run Hfetch_run;
      exact (scalar_mseccfg_csrrw_illegal_active board mem (set_icache (set_tlb h tlb) ic) sampled fetched step_no
        raw rs1 rd tdispatch tf Hbody Hmachine_priv Hlanding Hdecode Hdispatch_run Hfetch_run))
    ltac:(intro Hf;
      eapply StepUsing_CSRFault with (op := CsrRW) (rd := rd) (csr := mseccfg_address)
        (src_v := read_xreg h rs1) (do_write := true); try eassumption;
      [left; exists rs1; repeat split; reflexivity|];
      cbn beta iota zeta; destruct (bool_decide (bv_unsigned rd = 0));
      [right; split; [reflexivity|exists (Z_to_bv 64 0); split;
        [reflexivity|apply scalar_source_csr_write_mseccfg_none]]|
       left; split; [reflexivity|apply scalar_source_csr_read_mseccfg_none]])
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

Definition scalar_exact_board_observed_mseccfg_csrrw_trap_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rs1 rd,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) = Some (I_CSRReg CsrRW rd rs1 mseccfg_address) /\
      ST.register_lookup sail_priv_reg s = ST.Machine.

Theorem scalar_exact_board_observed_mseccfg_csrrw_trap_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mseccfg_csrrw_trap_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rs1 & rd & Htyped & Hcompressed & Hsource_decode & Hguard).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  assert (Hmachine_priv : hart_priv h = PrivM).
  { rewrite Hguard in Hpriv. destruct (hart_priv h); discriminate || reflexivity. }
  destruct (scalar_exact_board_reachable_observed_mseccfg_csrrw_trap initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rs1 rd
    Hinvariant Hrun Htyped Hcompressed Hsource_decode Hmachine_priv) as (_ & _ & Hlabel & txns & tlb & ic &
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
