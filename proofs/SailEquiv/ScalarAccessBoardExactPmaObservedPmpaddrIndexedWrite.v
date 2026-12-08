(** * Exact observed replay of machine indexed PMP address CSRRW/I *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge XRegBridge
  BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule ICacheBoundary
  ScalarAccessMachineStatusWriteHart ScalarAccessPmpaddrWriteExact
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrIndexedWriteBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaObservedPmpaddrIndexedWriteFetch
  ScalarAccessBoardExactPmaPmpaddrIndexedWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_retires_with_fetch `{FloatOps}
    initial_ram disk sectors index (Hindex : (index < 16)%nat) i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input index i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists operand rd immediate txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_pmpaddr_indexed_csrrw_old index Hindex h rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    ((exists result, fetch_instr_direct cfg h txns result) /\
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys)) /\
    csr_write (hart_csr h) PrivM (scalar_pmpaddr_indexed_csr index)
      (scalar_status_operand h immediate operand) = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_fetch initial_ram disk sectors
    index i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (operand & rd & immediate & txns & tlb & ic & fetched & tf
      & Hpriv & Hactive & Hnone & Hobserved & Hmatch & Hsafe & Hdecode).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hadmit as (Htail & Hexit & Htick & _).
  rewrite Hexit, Htick in Hactual.
  assert (Havailable : exists cs', csr_write (hart_csr h) PrivM (scalar_pmpaddr_indexed_csr index)
    (scalar_status_operand h immediate operand) = Some cs') by (now apply scalar_pmpaddr_indexed_source_write_available).
  destruct Havailable as (cs' & Hwrite).
  destruct (scalar_exact_board_pmpaddr_indexed_csrrw_from_matched_fetch sys h s (input_step_no i)
    index Hindex operand rd immediate tlb ic txns fetched tf cs'
    Hboundary Htail Hactive Hnone Hpriv Hwrite Hmatch Hsafe Hdecode)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & _).
  subst paired.
  pose proof Hmatch as (Hsource & Hbus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_pmpaddr_indexed_csrrw_word index operand rd immediate)
    (Some (scalar_pmpaddr_indexed_csrrw_source_insn index operand rd immediate)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  exists operand, rd, immediate, txns, tlb, ic, cs'.
  split.
  { split; [eexists; exact Hsource|exact Hbus]. }
  refine (conj Hwrite (conj Hlabel (conj Hobserved (conj Hclock _)))).
  split; [|exact (conj Hwaiting (conj Hmem Hcontrols))].
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    change (icache_byte_matches_ram (sys_ram sys)
      (hart_icache (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs')
        rd (scalar_pmpaddr_indexed_csrrw_old index Hindex h rd)))).
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_retires `{FloatOps}
    initial_ram disk sectors index (Hindex : (index < 16)%nat) i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input index i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists operand rd immediate txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_pmpaddr_indexed_csrrw_old index Hindex h rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    csr_write (hart_csr h) PrivM (scalar_pmpaddr_indexed_csr index)
      (scalar_status_operand h immediate operand) = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_retires_with_fetch initial_ram disk sectors
    index Hindex i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (operand & rd & immediate & txns & tlb & ic & cs' & _ & Hretired).
  exists operand, rd, immediate, txns, tlb, ic, cs'. exact Hretired.
Qed.

Theorem scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors index (Hindex : (index < 16)%nat) :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input index).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_retires initial_ram disk sectors
    index Hindex i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (operand & rd & immediate & txns & tlb & ic & cs'
      & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd
      (scalar_pmpaddr_indexed_csrrw_old index Hindex h rd)) (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Definition scalar_exact_board_observed_machine_pmpaddr_csrrw_input i s mem : Prop :=
  exists index, (index < 16)%nat /\
    scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input index i s mem.

Corollary scalar_exact_board_observed_machine_pmpaddr_csrrw_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_machine_pmpaddr_csrrw_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct Hadmit as (index & Hindex & Hindexed).
  exact (scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_ram_outcome_matcher
    initial_ram disk sectors index Hindex i sys h s waiting final final_mem trace
    Hinvariant Hpmm Hindexed Hrun).
Qed.
