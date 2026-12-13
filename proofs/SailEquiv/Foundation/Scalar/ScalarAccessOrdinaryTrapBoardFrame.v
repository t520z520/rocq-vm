(** * Cache, device and configuration frame of an ordinary address trap *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge FenceEquiv
  EcallEbreakEquiv IrqEquivTrapBoundary IrqEquivSourceMipBridge SailIrqUpdate
  SailBoardInputs ClintEquiv_Profile SigEquiv ScalarAccessSupervisorTrap
  ScalarAccessTrappedMacro ScalarAccessBoardControls ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Opaque supervisor_sync_store_state sync_write_state.

Theorem scalar_address_trap_board_frame sys h' ram' s pm code addr dest (delegated : bool) :
  let raw_handler := if delegated
    then supervisor_sync_store_state s pm (sail_pc s) (Z_to_bv 6 code) addr
    else sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr in
  let committed := interrupt_try_step_state (put_sail_nextpc raw_handler dest) in
  let final := tick_clock_state committed in
  R_sail_board_devices sys s ->
  R_sail_board_devices (scalar_source_board_tick (scalar_source_board h' sys ram')) final /\
  scalar_board_controls_preserved s final /\
  ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s /\
  sail_mip_raw final = sail_mip_raw s.
Proof.
  intros raw_handler committed final [Hclint Hsig].
  assert (Hcontrol : scalar_board_controls_preserved s final).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction.
    all: unfold final, committed; rewrite (scalar_trap_macro_lookup_other _ raw_handler dest) by reflexivity.
    all: unfold raw_handler.
    all: (destruct delegated;
      [apply supervisor_sync_store_state_frame | apply sync_write_state_frame]); discriminate. }
  assert (Hcache : ST.register_lookup sail_tlb_reg final = ST.register_lookup sail_tlb_reg s).
  { unfold final, committed. rewrite scalar_trap_macro_lookup_other by reflexivity.
    unfold raw_handler. destruct delegated.
    - apply supervisor_sync_store_state_frame; discriminate.
    - apply sync_write_state_frame; discriminate. }
  assert (Hmip : sail_mip_raw final = sail_mip_raw s).
  { unfold sail_mip_raw, final, committed. rewrite scalar_trap_macro_lookup_other by reflexivity.
    unfold raw_handler. destruct delegated.
    - now rewrite (supervisor_sync_store_state_frame s pm (sail_pc s) (Z_to_bv 6 code) addr r_mip)
        by discriminate.
    - now rewrite (sync_write_state_frame s (sail_pc s) (Z_to_bv 6 code) addr r_mip)
        by discriminate. }
  split; [|exact (conj Hcontrol (conj Hcache Hmip))].
  constructor.
  - change (R_clint_hart_zero (clint_tick (sys_clint sys)) (tick_clock_state committed)).
    apply clint_clock_tick_preserves_R_hart_zero.
    destruct Hclint as [Hmsip Hcmp Htime]. constructor;
      unfold committed, interrupt_try_step_state, put_sail_pc, put_sail_nextpc;
      rewrite SailPostlude.sail_postlude_dispatch_lookup_other, !register_lookup_set_other
        by reflexivity;
      unfold raw_handler; destruct delegated;
      first [rewrite supervisor_sync_store_state_frame by discriminate |
             rewrite sync_write_state_frame by discriminate]; assumption.
  - change (R_sail_sig (sys_sig sys) final). unfold R_sail_sig in *.
    unfold final, committed; rewrite !scalar_trap_macro_lookup_other by reflexivity.
    unfold raw_handler; destruct delegated;
      [rewrite !supervisor_sync_store_state_frame by discriminate |
       rewrite !sync_write_state_frame by discriminate]; exact Hsig.
Qed.
