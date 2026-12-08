(** * Exact architectural and physical endpoints at the first WFI timer wake *)
From Stdlib Require Import List ZArith NArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness SeqMacroOutcome
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiIdleSuffix ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiTimerCompare ScalarAccessExactBoardWfiWaitingEndpoint.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_wake_at_compare_endpoint `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let count := scalar_clint_ticks_until_mtip (sys_clint sys) 0%nat in
  let outcomes := repeat HWfiIdle count ++ [HWfiWake] in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  csr_mie (hart_csr h) = Z_to_bv 64 128 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds outcomes /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs outcomes sysf hf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (S count) step_no /\
    map input_mtime inputs = scalar_wfi_sampled_times (S count) (sys_clint sys) /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hf = retire_waiting_wfi (Nat.iter count tick_waiting_hart h) /\
    hart_pc hf = bv_add_Z (hart_pc h) 4 /\
    csr_mcycle (hart_csr hf) =
      (if bv_bit (csr_mcountinhibit (hart_csr h)) 0%N then csr_mcycle (hart_csr h)
       else bv_add_Z (csr_mcycle (hart_csr h)) (Z.of_nat (S count))) /\
    sys_clint sysf = Nat.iter (S count) clint_tick (sys_clint sys) /\
    sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros board mem count outcomes Hboundary Hwait Hslot Hmie.
  destruct (scalar_exact_board_wfi_wake_at_compare ram_size sys h s step_no
    Hboundary Hwait Hslot Hmie)
    as (inputs & rounds & sysf & hf & sf & Hsail & Hsource & Hnumbers & Htimes
      & _ & Hfinal & _ & Hclint & Hrom & Hram & Htraces & Hfinal_slot).
  exists inputs, rounds, sysf, hf, sf.
  split; [exact Hsail|]. split; [exact Hsource|].
  split; [exact Hnumbers|]. split; [exact Htimes|]. split; [exact Hfinal|].
  split; [exact (scalar_exact_board_source_wfi_wake_endpoint _ _ _ _ _ _ _ Hsource count eq_refl)|].
  split; [exact (scalar_exact_board_source_wfi_wake_pc _ _ _ _ _ _ _ count Hsource eq_refl)|].
  split.
  { exact (scalar_exact_board_source_wfi_wake_cycle_delta _ _ _ _ _ _ _ count Hsource eq_refl). }
  exact (conj Hclint (conj Hrom (conj Hram (conj Htraces Hfinal_slot)))).
Qed.
