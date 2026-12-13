(** * Exact observed rounds whose only bus transactions are RAM fetches *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv MachineRegisterEquiv BoardMmioTrace DecodeEquiv_Upper ExecEquiv_Upper
  ScalarAccessBoardExactPmaBaseAluSchedule ScalarAccessPmpcfgWriteBody ScalarAccessPmpaddrIndexedWriteBody
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessSourceBoardMacro ScalarAccessPmpaddrIndexedCsr ScalarAccessEpcWrite
  ScalarAccessBoardEpcWrite ScalarAccessCsrDecodeSymbolicComplete ScalarAccessCsrDecodeComplete
  CsrComposition CsrEquiv_DecodeMscratch ScalarAccessPrivPmpDenied
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWriteFetch
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWrite ScalarAccessBoardExactPmaObservedPmpcfgWriteFetch
  ScalarAccessBoardExactPmaObservedPmpcfgWrite ScalarAccessBoardExactPmaObservedUpper
  ScalarAccessBoardExactPmaUpperSchedule ScalarAccessBoardExactPmaObservedEpcWrite
  ScalarAccessBoardExactPmaObservedXret ScalarAccessBoardExactPmaObservedPrivPmpFault.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactFetchMatchers.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_fetch_only_outcome_matcher (admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) : Prop :=
  forall i sys h s waiting s1 mem1 trace,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    scalar_pmm_disabled s PrivM ->
    admissible i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting s1 mem1 trace ->
    exists sys1 h1 observation,
      mem1 = board_memory sys1 /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s waiting sys1 h1 s1 trace observation /\
      board_mmio_trace board (macro_bus_trace observation) = [].

Lemma scalar_exact_board_fetch_only_outcome_matcher_union left right :
  scalar_exact_board_fetch_only_outcome_matcher left ->
  scalar_exact_board_fetch_only_outcome_matcher right ->
  scalar_exact_board_fetch_only_outcome_matcher (fun i s m => left i s m \/ right i s m).
Proof.
  intros Hleft Hright i sys h s waiting sf memf trace Hboundary Hpmm [Hphase | Hphase] Hrun.
  - exact (Hleft i sys h s waiting sf memf trace Hboundary Hpmm Hphase Hrun).
  - exact (Hright i sys h s waiting sf memf trace Hboundary Hpmm Hphase Hrun).
Qed.

Theorem scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_fetch_only_matcher
    index (Hindex : (index < 16)%nat) :
  scalar_exact_board_fetch_only_outcome_matcher
    (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input index).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_retires_with_fetch initial_ram disk sectors
    index Hindex i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (operand & rd & immediate & txns & tlb & ic & cs'
      & ((result & Hfetch) & Hbus) & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd
      (scalar_pmpaddr_indexed_csrrw_old index Hindex h rd)) (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) txns result Hfetch Hbus).
  }
  constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_machine_pmpcfg_csrrw_fetch_only_matcher :
  scalar_exact_board_fetch_only_outcome_matcher
    scalar_exact_board_observed_machine_pmpcfg_csrrw_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_pmpcfg_csrrw_retires_with_fetch initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (second & operand & rd & immediate & txns & tlb & ic & cs'
      & ((result & Hfetch) & Hbus) & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd
      (scalar_pmpcfg_csrrw_old second h rd)) (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) txns result Hfetch Hbus).
  }
  constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_epc_write_fetch_only_matcher :
  scalar_exact_board_fetch_only_outcome_matcher
    scalar_exact_board_observed_epc_write_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & operand & rd & supervisor & immediate & Htyped & Hcompressed & Hsource_decode).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbits : ST.instr_info_instbits info = encode_csr_raw (scalar_epc_addr supervisor)
    operand rd immediate ST.CSRRW).
  { unfold scalar_epc_source_insn in Hsource_decode. destruct immediate.
    - exact (scalar_decoded_csrimm_is_encoded _ (scalar_epc_addr supervisor) operand rd ST.CSRRW Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ (scalar_epc_addr supervisor) operand rd ST.CSRRW Hsource_decode). }
  destruct (scalar_exact_board_reachable_observed_epc_write_retires_with_fetch
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info operand rd supervisor immediate
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source)
    as (txns & tlb & ic & cs' & ((result & Hfetch) & Hbus) & _ & Hsource & _ & _ & _ & Hclock & Hnext & _ & Hmem & Hcontrols & _).
  eexists _, _, (mkHartMacroObservation HRetired txns). split; [exact Hmem|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) txns result Hfetch Hbus).
  }
  constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_xret_fetch_only_matcher :
  scalar_exact_board_fetch_only_outcome_matcher scalar_exact_board_observed_xret_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & sret & Htyped &
    Hcompressed & Hkind & Hperm).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  destruct (scalar_exact_board_reachable_observed_xret_round_with_fetch initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info sret (conj Hinvariant Hpmm)
    Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hkind Hperm)
    as (_ & txns & tlb & ic & ((result & Hfetch) & Hbus) & Hsource & _ & _ & _ & _ & _ & _ & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) txns result Hfetch Hbus).
  }
  constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact (proj1 Hnext).
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_illegal_priv_pmp_fetch_only_matcher :
  scalar_exact_board_fetch_only_outcome_matcher
    scalar_exact_board_observed_illegal_priv_pmp_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & target & operand & rd & immediate & op & Htyped & Hcompressed & Hbits & Hgate).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_observed_priv_pmp_denied_related h s target
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hgate) as Hdenied.
  destruct (scalar_exact_board_reachable_observed_illegal_priv_pmp_with_fetch initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info target operand rd immediate op
    Hinvariant Hrun Htyped Hbits Hcompressed Hdenied) as (_ & _ & Hlabel & txns & tlb & ic & ((result & Hfetch) & Hbus) &
      Hsource & Hclock & Hnext & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation (HTrap false (exception_code ExcIllegalInstr)
    (zext64 (scalar_priv_pmp_word target operand rd immediate op))) txns).
  split; [exact Hmem|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) txns result Hfetch Hbus).
  }
  constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (HTrap false (exception_code ExcIllegalInstr)
        (zext64 (scalar_priv_pmp_word target operand rd immediate op)))). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_observed_upper_fetch_only_matcher :
  scalar_exact_board_fetch_only_outcome_matcher
    scalar_exact_board_observed_upper_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hbits).
  assert (Hupper : exists op, bv_extract 0 7 (ST.instr_info_instbits info) = uop_opcode op).
  { destruct Hbits as [Hbits | Hbits]; [exists ST.LUI | exists ST.AUIPC]; assumption. }
  destruct Hupper as (op & Hopcode).
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock i s (board_memory sys) waiting final final_mem trace
    Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_upper_retires_with_fetch
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info op Hinvariant Hfixed Hretired Htyped Hcompressed Hopcode)
    as (fetch_txns & tlb & ic & ((result & Hfetch) & Hbus) & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (raw := ST.instr_info_instbits info).
  set (writeback := write_xreg (set_icache (set_tlb h tlb) ic)
    (bv_extract 7 5 raw) (upper_result h (bv_extract 12 20 raw) op)).
  set (retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))).
  exists sys', retired, (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  split. 2: {
    exact (scalar_exact_board_source_fetch_projects_empty h (sys_ram sys) fetch_txns result Hfetch Hbus).
  }
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ExactFetchMatchers.
