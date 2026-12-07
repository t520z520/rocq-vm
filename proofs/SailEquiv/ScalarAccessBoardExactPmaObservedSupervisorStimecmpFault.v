(** * Replay typed illegal Supervisor stimecmp reads *)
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
  ScalarAccessBoardExactPmaRamOutcomeSchedule CsrEquiv_SupervisorVecSatp
  ScalarAccessMachineTrapCsrRead ScalarAccessMachineStimecmpRead
  ScalarAccessSupervisorStimecmpFault ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessCsrDecodeComplete CsrComposition CsrExecCore.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_observed_stimecmp_read_illegal_permitted s : Prop :=
  ST.register_lookup sail_priv_reg s = ST.Supervisor /\
  andb (bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) 63)
    (bv_bit (ST.register_lookup (ST.R_bitvector_32 ST.mcounteren) s) 1) = false.

Local Lemma scalar_stimecmp_read_illegal_execute board_cfg mem h body rd immediate clear :
  R_hart h body -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  exists tr, sail_run (sail_scalar_physical_effects board_cfg)
    (Sail.execute (machine_stimecmp_read_insn rd immediate clear))
    (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr.
Proof.
  intros Hbody Hpriv Hbad Hmisa.
  assert (HS : exists tr, sail_run (with_registers reject_effects)
    (Sail.currentlyEnabled ST.Ext_S) body true body tr).
  { apply sail_misa_s_enabled_run.
    change (bv_bit (ST.register_lookup SailPostlude.sail_misa_reg body) 18 = true).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hbody)), Hmisa. reflexivity. }
  destruct (sail_execute_supervisor_stimecmp_read_illegal reject_effects h body rd immediate clear
    Hbody Hpriv Hbad HS) as [tr Hrun].
  exists tr. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board_cfg mem _ _ _ _ _ _ Hrun).
Qed.

Local Lemma scalar_observed_stimecmp_read_illegal_execution board_cfg step_no h sampled mem
    fetched t_dispatch t_fetch active_final t_active info rd immediate clear :
  let effects := sail_scalar_physical_effects board_cfg in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_hart h fetched -> hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
  csr_misa (hart_csr h) = rva20s64_misa ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base (machine_stimecmp_read_word rd immediate clear)) (fetched, mem) t_fetch ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active ->
  active_final = (body, mem).
Proof.
  intros effects body Hfetched Hpriv Hbad Hmisa Hdispatch Hfetch Hactive.
  assert (Hreenter : sail_run effects
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run effects (Sail.ext_decode (machine_stimecmp_read_word rd immediate clear))
    (fetched, mem) (machine_stimecmp_read_insn rd immediate clear) (fetched, mem) []).
  { pose proof (scalar_sail_decode_csr_symbolic sup_stimecmp_addr rvc_x0 rd immediate
      (machine_trap_csr_read_op clear)) as Hsail.
    change (Sail.ext_decode (machine_stimecmp_read_word rd immediate clear) =
      ST.returnM (machine_stimecmp_read_insn rd immediate clear)) in Hsail.
    rewrite Hsail. constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board_cfg step_no sampled mem
    fetched mem fetched mem (machine_stimecmp_read_word rd immediate clear) (machine_stimecmp_read_insn rd immediate clear) false t_dispatch [] t_fetch []
    (ST.Step_Execute (ST.Illegal_Instruction tt, info)) active_final t_active
    Hdispatch Hreenter Hfetch Hdecode (R_hart_no_landing_pad _ _ Hfetched) Hactive)
    as (executed & result & te & Hexecute & Htail).
  assert (Hbody : R_hart h body) by now apply R_hart_put_sail_nextpc.
  destruct (scalar_stimecmp_read_illegal_execute board_cfg mem h body rd immediate clear Hbody Hpriv Hbad Hmisa) as [tr Hexpected].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hexpected) as (-> & -> & _).
  exact (proj2 Htail).
Qed.

Theorem scalar_exact_board_reachable_observed_illegal_stimecmp_read `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info rd immediate clear :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let tval := zext64 (machine_stimecmp_read_word rd immediate clear) in
  let ctx := scalar_address_exception_context (ST.E_Illegal_Instr tt) tval in
  let outcome := HTrap false (exception_code ExcIllegalInstr) tval in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Illegal_Instruction tt, info))) ->
  ST.instr_info_instbits info = (machine_stimecmp_read_word rd immediate clear) ->
  ST.instr_info_compressed info = false ->
  hart_priv h = PrivS ->
  stimecmp_accessible (hart_csr h) PrivS = false ->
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
  intros mem initial tval ctx outcome Hinvariant Hactual Htyped Hbits Hcompressed Hpriv Hbad.
  assert (Hcontext : Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (Sail.zero_extend' 64 (ST.instr_info_instbits info)) = ctx).
  { rewrite Hbits. exact (scalar_illegal_instr_exception_context (machine_stimecmp_read_word rd immediate clear)). }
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
  assert (Hbase : result = ST.F_Base (machine_stimecmp_read_word rd immediate clear)).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & Hcompressed_rvc & Hword)].
    - rewrite Hbits in Hword. now rewrite Hword.
    - rewrite Hcompressed in Hcompressed_rvc. discriminate. }
  subst result.
  assert (Hexact : exists ic, source = FetchOk 4 (machine_stimecmp_read_word rd immediate clear) (decode32 (machine_stimecmp_read_word rd immediate clear)) tlb ic).
  { inversion Hagree; subst. eauto. }
  destruct Hexact as [ic ->].
  assert (Hdecode : decode32 (machine_stimecmp_read_word rd immediate clear) =
    Some (machine_stimecmp_read_source_insn rd immediate clear)).
  { unfold machine_stimecmp_read_word, machine_stimecmp_read_source_insn,
      machine_trap_csr_read_op, machine_trap_csr_read_source_op.
    destruct immediate, clear.
    - apply (vm_decode_csr_imm sup_stimecmp_addr rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_imm sup_stimecmp_addr rvc_x0 rd ST.CSRRS).
    - apply (vm_decode_csr_reg sup_stimecmp_addr rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_reg sup_stimecmp_addr rvc_x0 rd ST.CSRRS). }
  rewrite Hdecode in Hmatch, Hsource.
  assert (Hfetch_hart : R_hart h fetched).
  { pose proof Hmatch as (_ & _ & _ & _ & _ & _ & Hframe).
    pose proof (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
      as (_ & _ & _ & Hsampled & _ & _ & _ & _).
    exact (R_hart_frame_tlb _ _ _ Hsampled Hframe). }
  assert (Hmisa : csr_misa (hart_csr h) = rva20s64_misa).
  { rewrite <- (R_mc_misa _ _ (R_hart_machine_csrs _ _
      (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
    exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
  pose proof (scalar_observed_stimecmp_read_illegal_execution board step_no h sampled mem fetched td tf
    executed ta info rd immediate clear Hfetch_hart Hpriv Hbad Hmisa Hdispatch Hfetch Hrun) as Hexecuted.
  subst executed.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary ltac:(now exists td)) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hmachine & Hvec & _).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (machine_stimecmp_read_word rd immediate clear) (Some (machine_stimecmp_read_source_insn rd immediate clear)) tlb ic
    (sys_ram sys) ltac:(lia) Hcache Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_illegal_from_matched_fetch_with_controls sys h s step_no 4 (machine_stimecmp_read_word rd immediate clear)
    (Some (machine_stimecmp_read_source_insn rd immediate clear)) (ST.F_Base (machine_stimecmp_read_word rd immediate clear)) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    ltac:(intros; exists info, ta; exact (conj Hbits Hrun))
    (supervisor_stimecmp_read_source_illegal cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h txns (machine_stimecmp_read_word rd immediate clear)
      tlb ic rd immediate clear Hpriv Hbad Hwait Hnone)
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

Definition scalar_exact_board_observed_illegal_stimecmp_read_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Illegal_Instruction tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = machine_stimecmp_read_word rd immediate clear /\
      scalar_observed_stimecmp_read_illegal_permitted s.

Theorem scalar_exact_board_observed_illegal_stimecmp_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_illegal_stimecmp_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rd & immediate & clear & Htyped & Hcompressed & Hbits & Hsupervisor & Hgate).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrelated.
  assert (Hpriv : hart_priv h = PrivS).
  { pose proof (R_hart_privilege _ _ Hrelated) as Hpriv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s =
      sail_privilege_of (hart_priv h)) in Hpriv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Supervisor) in Hsupervisor.
    rewrite Hsupervisor in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbad : stimecmp_accessible (hart_csr h) PrivS = false).
  { pose proof (R_hart_machine_extra_csrs _ _ Hrelated) as Hcsrs.
    unfold stimecmp_accessible, sstc_enabled.
    rewrite <- (R_me_menvcfg _ _ Hcsrs), <- (R_me_mcounteren _ _ Hcsrs).
    exact Hgate. }
  destruct (scalar_exact_board_reachable_observed_illegal_stimecmp_read initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info rd immediate clear
    Hinvariant Hrun Htyped Hbits Hcompressed Hpriv Hbad) as (_ & _ & Hlabel & txns & tlb & ic &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 (machine_stimecmp_read_word rd immediate clear))) txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 (machine_stimecmp_read_word rd immediate clear)))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
