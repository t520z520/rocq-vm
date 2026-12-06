(** * Counter-gate facts for a WFI body at the reset Bare boundary *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge
  SailBoardInputs IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessBoardBoundary
  ScalarAccessBoardInitialBare HartStateEquiv MachineRegisterEquiv WfiEquiv.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

(** The generated WFI wait-state write preserves both retirement filters.
    Starting from the checked reset boundary, their values remain unfiltered
    after the board MIP callback, retirement sampling, nextPC update, and the
    final HART_WAITING write. *)
Theorem scalar_board_reset_wfi_entry_counter_filters_clear
    ram_size (ram : RamState) (disk : gmap Z byte) (sectors : Z) info :
  4 <= ram_size <= 0x80000000 ->
  let s := scalar_board_reset_sail_state ram_size in
  let s_irq := sail_mip_before_callback s in
  let s_sample := sample_retirement_state s_irq in
  let s_body := put_sail_nextpc s_sample (@add_vec_int 64 (sail_pc s_sample) 4) in
  let s_wait := sail_wfi_wait_state s_body info in
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_wait)
    (ST.register_lookup ClockBridge.sail_priv_reg s_wait) = ('b"0") /\
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_wait)
    (ST.register_lookup ClockBridge.sail_priv_reg s_wait) = ('b"0").
Proof.
  intros Hsize s s_irq s_sample s_body s_wait.
  destruct (scalar_board_reset_starts_at_bare_boundary ram_size ram disk sectors Hsize)
    as (Hboundary & _).
  pose proof (R_hart_privilege _ _
    (scalar_boundary_hart_related _ _ _ Hboundary)) as Hpriv.
  change (ST.register_lookup ClockBridge.sail_priv_reg s = ST.Machine) in Hpriv.
  destruct (scalar_board_reset_sampled_filter_registers_clear ram_size) as [Hcycle Hretire].
  fold s s_irq in Hcycle, Hretire.
  assert (Hframe : forall r,
      ST.register_beq r SailPostlude.sail_hart_state_reg = false ->
      ST.register_beq r sail_nextpc_reg = false ->
      ST.register_beq r sail_minstret_increment_reg = false ->
      ST.register_lookup r s_wait = ST.register_lookup r s_irq).
  { intros r Hstate Hnext Hinc.
    unfold s_wait, s_body, s_sample, sail_wfi_wait_state, put_sail_nextpc.
    now rewrite !register_lookup_set_other, sample_retirement_lookup_other by assumption. }
  assert (Hwait_priv : ST.register_lookup ClockBridge.sail_priv_reg s_wait = ST.Machine).
  { rewrite Hframe by reflexivity.
    unfold s_irq, sail_mip_before_callback. now rewrite register_lookup_set_other by reflexivity. }
  rewrite Hwait_priv. split.
  - rewrite Hframe by reflexivity. rewrite Hcycle. vm_compute. reflexivity.
  - rewrite Hframe by reflexivity. rewrite Hretire. vm_compute. reflexivity.
Qed.
