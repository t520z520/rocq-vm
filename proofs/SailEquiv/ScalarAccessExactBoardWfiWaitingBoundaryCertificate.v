(** * Slot 16 safety for every unforced round at an exact WFI boundary *)
From Stdlib Require Import ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailBoardInputs HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPmaRangeComposition ScalarAccessUpdateMip ScalarAccessWfiWakeDecision
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessWfiIdleSlot16Trace
  ScalarAccessWfiWakeSlot16Trace.

Open Scope Z_scope.

Theorem scalar_exact_board_wfi_boundary_slot16 ram_size sys h s step_no :
  let i := sail_board_macro_input ram_size sys step_no false in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros i mem Hboundary Hwait.
  set (board := sail_rva20s64_board_config ram_size).
  destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait) as (info & Hwaiting & _).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary). reflexivity. }
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (ti & Hirq & Hirq_rel & Hinputs & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S
    (ST.register_lookup sail_r_misa (sail_mip_before_callback s))) ('b"1") = true).
  { now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (sail_wfi_sampled_should_wake_matches_pending reject_effects h
    (sail_mip_before_callback s) (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    Hirq_rel HS_irq Hinputs Hmask) as (tw & Hwake).

  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hwake)
    as Hphysical_wake.
  remember (bool_decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) <> Z_to_bv 64 0)) as wake in Hphysical_wake.
  destruct wake.
  - exact (sail_scalar_certify_wfi_wake_round_slot16_from_phases ram_size i s mem
      (sail_mip_before_callback s) info ti tw eq_refl eq_refl HS Hwaiting
      (R_hart_no_trigger_index _ _ Hhart) Hirq Hphysical_wake).
  - exact (sail_scalar_certify_wfi_idle_round_slot16_from_phases ram_size i s mem
      (sail_mip_before_callback s) info ti tw eq_refl eq_refl HS Hwaiting Hirq Hphysical_wake).
Qed.
