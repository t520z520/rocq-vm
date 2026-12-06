(** * Derive generated decoder guards from source board reachability *)
From Stdlib Require Import Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From SailStdpp Require Import Values Operators_mwords.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  MachineRegisterEquiv ClockBridge IrqEquivTimerProfile IrqEquivUpdateFull BoardMisaPreservation
  ScalarAccessBoardBoundary ScalarAccessUpdateMip.
From RocqVMProofs.SailEquiv Require SailPostlude.

Definition scalar_sail_misa_bit_enabled (s : ST.regstate)
    (get_bit : word64 -> bv 1) : Prop :=
  @eq_vec 1 (get_bit (ST.register_lookup sail_r_misa s)) ('b"1") = true.

Theorem scalar_board_misa_matches_platform sys h s :
  R_scalar_board_boundary sys h s ->
  sys_misa_profile sys ->
  ST.register_lookup sail_r_misa s = rva20s64_misa.
Proof.
  intros Hboundary Hmisa.
  change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa).
  rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _
    (scalar_boundary_hart_related _ _ _ Hboundary))).
  exact (Hmisa _ _ (scalar_boundary_hart0 _ _ _ Hboundary)).
Qed.

Theorem scalar_board_misa_matches_platform_from_reset `{FloatOps}
    board pc dtb ram disk sectors sys h s :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  R_scalar_board_boundary sys h s ->
  ST.register_lookup sail_r_misa s = rva20s64_misa.
Proof.
  intros Hsteps Hboundary. apply (scalar_board_misa_matches_platform sys h s Hboundary).
  exact (reachable_system_misa_profile board pc dtb ram disk sectors sys Hsteps).
Qed.

Theorem scalar_board_misa_extension_bits s :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  scalar_sail_misa_bit_enabled s Sail._get_Misa_A /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_B /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_C /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_D /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_F /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_I /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_M /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_S /\
  scalar_sail_misa_bit_enabled s Sail._get_Misa_U.
Proof.
  intro Hmisa. unfold scalar_sail_misa_bit_enabled. rewrite Hmisa.
  repeat split; reflexivity.
Qed.

Lemma scalar_board_misa_at_retirement_sample s :
  ST.register_lookup sail_r_misa (sample_retirement_state (sail_mip_before_callback s)) =
    ST.register_lookup sail_r_misa s.
Proof.
  rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
  reflexivity.
Qed.
