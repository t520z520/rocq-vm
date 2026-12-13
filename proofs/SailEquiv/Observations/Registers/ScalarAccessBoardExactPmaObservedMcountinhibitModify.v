(** * Exact observed replay of machine mcountinhibit CSRRS/CSRRC *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge XRegBridge
  BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule ICacheBoundary
  ScalarAccessMachineStatusWriteHart ScalarAccessMachineMcountinhibitRead
  ScalarAccessMachineMcountinhibitWriteBody ScalarAccessMachineMcountinhibitModifyBody
  ScalarAccessBoardTrapCsrRound ScalarAccessCauseModify CounterCsrWrite
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaObservedMcountinhibitModifyFetch
  ScalarAccessBoardExactPmaMcountinhibitModify.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_observed_machine_mcountinhibit_modify_retires `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_mcountinhibit_modify_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists operand rd immediate clear txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_mcountinhibit_csrrw_old h rd) in
    let retired := set_sbuf (scalar_round_csr_retire RoundMcountinhibit
      (negb (bool_decide (bv_unsigned operand = 0))) (hart_csr h)
      writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    scalar_mcountinhibit_modify_csr h operand immediate clear = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_mcountinhibit_csrrw_old h rd /\
    ST.register_lookup sail_mcountinhibit_reg final =
      (if bool_decide (bv_unsigned operand = 0) then csr_mcountinhibit (hart_csr h)
       else countinhibit_write_value (scalar_cause_modify_value
        (zext64 (csr_mcountinhibit (hart_csr h))) (scalar_status_operand h immediate operand) clear)) /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_machine_mcountinhibit_modify_fetch initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (operand & rd & immediate & clear & txns & tlb & ic & fetched & tf
      & Hpriv & Hactive & Hnone & Hobserved & Hmatch & Hsafe & _).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hadmit as (Hexit & Htick & _).
  rewrite Hexit, Htick in Hactual.
  destruct (scalar_mcountinhibit_modify_csr_available h operand immediate clear) as (cs' & Hwrite).
  destruct (scalar_exact_board_mcountinhibit_modify_from_matched_fetch sys h s (input_step_no i)
    operand rd immediate clear tlb ic txns fetched tf cs'
    Hboundary Hactive Hnone Hpriv Hwrite Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hclock & Hboundary'
      & Hpc & Hwb & Hcsr & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & _).
  subst paired.
  pose proof Hmatch as (Hsource & Hbus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_mcountinhibit_modify_word operand rd immediate clear)
    (Some (scalar_mcountinhibit_modify_source_insn operand rd immediate clear)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  assert (Hvalue : ST.register_lookup sail_mcountinhibit_reg final =
    (if bool_decide (bv_unsigned operand = 0) then csr_mcountinhibit (hart_csr h)
       else countinhibit_write_value (scalar_cause_modify_value
        (zext64 (csr_mcountinhibit (hart_csr h))) (scalar_status_operand h immediate operand) clear))).
  { rewrite Hcsr. exact (scalar_mcountinhibit_modify_selected _ _ _ _ _ Hwrite). }
  exists operand, rd, immediate, clear, txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hobserved (conj Hclock
    (conj _ (conj Hwaiting (conj Hmem (conj Hpc (conj Hwb (conj Hvalue Hcontrols)))))))))).
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    cbn [set_sbuf scalar_round_csr_retire set_pc].
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_observed_machine_mcountinhibit_modify_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_machine_mcountinhibit_modify_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_mcountinhibit_modify_retires initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (operand & rd & immediate & clear & txns & tlb & ic & cs'
      & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & _ & _ & _ & Hcontrols).
  set (h' := set_sbuf (scalar_round_csr_retire RoundMcountinhibit
      (negb (bool_decide (bv_unsigned operand = 0))) (hart_csr h)
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd
      (scalar_mcountinhibit_csrrw_old h rd)) (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
