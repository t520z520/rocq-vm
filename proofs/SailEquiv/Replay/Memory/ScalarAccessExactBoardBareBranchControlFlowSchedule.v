(** Branch-specific instantiation of the state-indexed control-flow schedule.
    The recursive certificate follows the exact pure branch successor HartState,
    so later branch predicates use registers from earlier retirements. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP.
From RocqVMProofs.SailEquiv Require Import
  SailBridge ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessExactBoardControlFlowRamSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareBranchMatchedRound.
From RocqVMProofs.SailEquiv Require Import BareFetch SailPhysicalBus MacroSchedule SeqMacroOutcome.
From RocqVM.Machine Require Import Virt.
Import ListNotations.

Inductive scalar_bare_branch_step :=
| BareBranchStep (op : ST.bop) (imm12 : bv 12) (rs1 rs2 : reg_id).

Definition scalar_bare_branch_step_fetch_width (_ : scalar_bare_branch_step) : Z := 4.
Definition scalar_bare_branch_step_next_hart (ram : RamState) (h : HartState)
    (step : scalar_bare_branch_step) : HartState :=
  match step with
  | BareBranchStep op imm12 rs1 rs2 =>
      scalar_bare_branch_next_hart h ram op imm12 rs1 rs2
  end.
Definition scalar_bare_branch_step_next_pc (ram : RamState) (h : HartState)
    (step : scalar_bare_branch_step) : paddr :=
  hart_pc (scalar_bare_branch_step_next_hart ram h step).
Definition scalar_bare_branch_step_ready := scalar_bare_branch_source_ready.
Definition scalar_bare_branch_step_head (ram : RamState) (pmp : PmpState)
    (h : HartState) (step : scalar_bare_branch_step) : Prop :=
  match step with
  | BareBranchStep op imm12 rs1 rs2 =>
      scalar_bare_branch_head ram pmp (hart_pc h) op imm12 rs1 rs2
  end.

Section BranchControlFlowSchedule.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_bare_branch_step_tick_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs (sail_rva20s64_board_config 0x80000000) sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition scalar_bare_branch_step_provider : Prop :=
  @ScalarAccessExactBoardControlFlowRamSchedule.control_flow_round_provider
    FO initial_ram disk sectors scalar_bare_branch_step
    scalar_bare_branch_step_next_pc
    scalar_bare_branch_step_next_hart scalar_bare_branch_step_ready
    scalar_bare_branch_step_head scalar_bare_branch_step_tick_input.

Theorem scalar_exact_board_bare_branch_step_provider :
  scalar_bare_branch_step_provider.
Proof.
  unfold scalar_bare_branch_step_provider,
    ScalarAccessExactBoardControlFlowRamSchedule.control_flow_round_provider.
  intros sys h s n step Hinv Hready Hhead.
  destruct step as [op imm12 rs1 rs2].
  cbn [scalar_bare_branch_step_head] in Hhead.
  destruct (scalar_exact_board_bare_branch_matched_round
      initial_ram disk sectors sys h s n op imm12 rs1 rs2 Hinv Hready Hhead)
    as (h' & sys' & final & trace & Hpc & Hpmp & Hready' & Hram & Hmemory
      & Htyped & Hrun & Hnext).
  subst h'.
  exists sys', final, trace, (mkHartMacroObservation HRetired
    (fetch32_txns (sys_ram sys) (hart_pc h))).
  split; [reflexivity|].
  split; [exact Hpmp|].
  split; [exact Hready'|].
  split; [exact Hram|].
  split; [exact Hmemory|].
  split; [exact Htyped|exact Hrun].
Qed.

Theorem scalar_exact_board_bare_branch_control_flow_schedule
    (sys : SysState) (h : HartState) (s : ST.regstate) (step_no : Z)
    (steps : list scalar_bare_branch_step) :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_branch_step_ready h ->
  @ScalarAccessExactBoardControlFlowRamSchedule.control_flow_certificate
    scalar_bare_branch_step scalar_bare_branch_step_next_pc
    scalar_bare_branch_step_next_hart scalar_bare_branch_step_head
    (sys_ram sys) (csr_pmp (hart_csr h)) h steps ->
  exists inputs boundaries observations sysf hf sf,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      sys h s inputs boundaries observations sysf hf /\
    length observations = length steps /\
    scalar_ram_outcome_last_state s boundaries = sf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) =
      mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Proof.
  intros Hinv Hready Hcert.
  exact (@ScalarAccessExactBoardControlFlowRamSchedule.control_flow_ram_schedule
    FO initial_ram disk sectors scalar_bare_branch_step
    scalar_bare_branch_step_next_pc
    scalar_bare_branch_step_next_hart scalar_bare_branch_step_ready
    scalar_bare_branch_step_head scalar_bare_branch_step_tick_input
    scalar_exact_board_bare_branch_step_provider
    sys h s step_no steps Hinv Hready Hcert).
Qed.

End BranchControlFlowSchedule.
