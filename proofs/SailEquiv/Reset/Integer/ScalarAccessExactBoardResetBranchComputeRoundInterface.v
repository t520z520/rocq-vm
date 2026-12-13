(** Typed exact round at a node of the reset compute/branch certificate. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
Import ListNotations.
Open Scope Z_scope.

Definition reset_adapter_board := sail_rva20s64_board_config 0x80000000.
Definition reset_adapter_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Definition reset_adapter_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs reset_adapter_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition reset_branch_compute_family_round_at `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate) (n : Z)
    (x : reset_branch_compute_step) : Prop :=
  forall (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    (Hready : reset_branch_compute_ready h)
    (Hhead : reset_branch_compute_head (sys_ram sys) (csr_pmp (hart_csr h)) h x),
  exists sys' final trace observation,
    hart_pc (reset_branch_compute_next_hart (sys_ram sys) h x) =
      reset_branch_compute_next_pc (sys_ram sys) h x /\
    csr_pmp (hart_csr (reset_branch_compute_next_hart (sys_ram sys) h x)) =
      csr_pmp (hart_csr h) /\
    reset_branch_compute_ready (reset_branch_compute_next_hart (sys_ram sys) h x) /\
    sys_ram sys' = sys_ram sys /\
    reset_adapter_memory sys' = reset_adapter_memory sys /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (reset_adapter_input sys n) sys h s false sys'
      (reset_branch_compute_next_hart (sys_ram sys) h x)
      final trace observation /\
    sail_macro_step (sail_scalar_physical_effects reset_adapter_board)
      n false (fun _ => true) s (reset_adapter_memory sys) false final
      (reset_adapter_memory sys') trace.
