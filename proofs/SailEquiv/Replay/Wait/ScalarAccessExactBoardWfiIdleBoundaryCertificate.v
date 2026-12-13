(** * A WFI idle slot-16 certificate from an exact waiting boundary *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailBoardInputs SailIrqUpdate HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardWfiIdleLabelledPhase ScalarAccessExactBoardWfiIdleWitness
  ScalarAccessWfiIdleSlot16Trace.

Open Scope Z_scope.

Theorem scalar_exact_board_wfi_boundary_idle_slot16 sys h s step_no :
  let i := sail_board_macro_input 0x80000000 sys step_no false in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = true ->
  csr_mie (hart_csr h) = Z_to_bv 64 0 ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros i mem Hboundary Hwait Hmie.
  destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait) as (info & Hwaiting & _).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary). reflexivity. }
  assert (Hmie_sail : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _
      (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
    exact Hmie. }
  destruct (scalar_exact_board_wfi_idle_phases_from_zero_mie i s mem info
    eq_refl eq_refl HS Hwaiting Hmie_sail)
    as (Hexit & Htick & saved & s_irq & ti & tw & Hextension & Hstate & Hupdate & Hwake).
  exact (sail_scalar_certify_wfi_idle_round_slot16_from_phases 0x80000000 i s mem
    s_irq saved ti tw Hexit Htick Hextension Hstate Hupdate Hwake).
Qed.
