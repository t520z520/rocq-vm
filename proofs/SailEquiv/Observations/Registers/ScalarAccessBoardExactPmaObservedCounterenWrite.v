(** * Exact observed replay of machine mcounteren and scounteren updates *)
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
  ScalarAccessCauseModify ScalarAccessCounterenWriteExact ScalarAccessCounterenWriteBody
  ScalarAccessCounterenModifyBody ScalarAccessMachineCounterenRead
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaObservedCounterenFetch
  ScalarAccessBoardExactPmaCounterenWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_counteren_write_result h supervisor operand immediate modify : word32 :=
  let src := scalar_counteren_operand h immediate operand in
  match modify with
  | None => scalar_counteren_write_value src
  | Some clear =>
      if bool_decide (bv_unsigned operand = 0)
      then scalar_counteren_selected supervisor (hart_csr h)
      else scalar_counteren_write_value
        (scalar_cause_modify_value (machine_counteren_value supervisor (hart_csr h)) src clear)
  end.

Local Lemma scalar_counteren_write_result_agrees h supervisor operand immediate modify cs' :
  scalar_counteren_write_csr h supervisor operand immediate modify = Some cs' ->
  scalar_counteren_selected supervisor cs' =
    scalar_counteren_write_result h supervisor operand immediate modify.
Proof.
  destruct modify as [clear|]; intro Hwrite.
  - exact (scalar_counteren_modify_selected h supervisor operand immediate clear cs' Hwrite).
  - exact (scalar_source_counteren_write_agrees supervisor (hart_csr h) cs'
      (scalar_counteren_operand h immediate operand) Hwrite).
Qed.

Theorem scalar_exact_board_observed_machine_counteren_write_retires `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_counteren_write_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists supervisor operand rd immediate modify txns tlb ic cs',
    let h_read := set_icache (set_tlb h tlb) ic in
    let writeback := write_xreg (set_csr h_read cs') rd (scalar_csrrw_counteren_old h supervisor rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    scalar_counteren_write_csr h supervisor operand immediate modify = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_csrrw_counteren_old h supervisor rd /\
    machine_counteren_lookup final supervisor = zext64
      (scalar_counteren_write_result h supervisor operand immediate modify) /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_machine_counteren_write_fetch initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (supervisor & operand & rd & immediate & modify & txns & tlb & ic & fetched & tf
      & Hpriv & Hactive & Hnone & Hobserved & Hmatch & Hsafe & _).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hadmit as (Hexit & Htick & _).
  rewrite Hexit, Htick in Hactual.
  destruct (ScalarAccessBoardExactPmaCounterenWrite.scalar_counteren_write_csr_available
    h supervisor operand immediate modify) as (cs' & Hwrite).
  destruct (scalar_exact_board_counteren_write_from_matched_fetch sys h s (input_step_no i)
    supervisor operand rd immediate modify tlb ic txns fetched tf cs'
    Hboundary Hactive Hnone Hpriv Hwrite Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hclock & Hboundary'
      & Hpc & Hwb & Hcsr & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & _).
  subst paired.
  pose proof Hmatch as (Hsource & Hbus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_counteren_write_word supervisor operand rd immediate modify)
    (Some (scalar_counteren_write_insn supervisor operand rd immediate modify)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  assert (Hvalue : machine_counteren_lookup final supervisor = zext64
    (scalar_counteren_write_result h supervisor operand immediate modify)).
  { rewrite Hcsr.
    change (zext64 (scalar_counteren_selected supervisor cs') =
      zext64 (scalar_counteren_write_result h supervisor operand immediate modify)).
    now rewrite (scalar_counteren_write_result_agrees h supervisor operand immediate modify cs' Hwrite). }
  exists supervisor, operand, rd, immediate, modify, txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hobserved (conj Hclock
    (conj _ (conj Hwaiting (conj Hmem (conj Hpc (conj Hwb (conj Hvalue Hcontrols)))))))))).
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    cbn [set_sbuf retire_to set_pc].
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_observed_machine_counteren_write_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_machine_counteren_write_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_counteren_write_retires initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (supervisor & operand & rd & immediate & modify & txns & tlb & ic & cs'
      & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & _ & _ & _ & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd
      (scalar_csrrw_counteren_old h supervisor rd)) (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
