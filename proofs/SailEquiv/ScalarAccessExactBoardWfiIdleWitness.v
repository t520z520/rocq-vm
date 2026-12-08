(** * Construct an exact-board WFI idle round when MIE is zero *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  MacroSchedule ClockBridge SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessExactBoardWfiWakeWitness ScalarAccessExactBoardWfiIdleLabelledPhase
  ScalarAccessExactBoardWfiWakeLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_wfi_idle_phases_from_pending i s mem info :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  neq_vec (and_vec (sail_mip_with_signals sampled) (ST.register_lookup r_mie s))
    sail_zero64 = false ->
  scalar_exact_board_wfi_idle_round_phases i s mem.
Proof.
  intros Hexit Htick HS Hwaiting sampled Hpending.
  destruct (sail_scalar_wfi_wake_decision_run (sail_rva20s64_board_config 0x80000000)
    s mem false HS Hpending) as (ti & tw & Hupdate & Hwake).
  split; [exact Hexit|]. split; [exact Htick|].
  exists info, (sail_mip_before_callback s), ti, tw.
  exact (conj HS (conj Hwaiting (conj Hupdate Hwake))).
Qed.

Theorem scalar_exact_board_wfi_idle_phases_from_zero_mie i s mem info :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup r_mie s = sail_zero64 ->
  scalar_exact_board_wfi_idle_round_phases i s mem.
Proof.
  intros Hexit Htick HS Hwaiting Hmie.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hand : @and_vec 64 (sail_mip_with_signals sampled) sail_zero64 = sail_zero64).
  { unfold and_vec, word_binop, MachineWord.and.
    change (bv_and (sail_mip_with_signals sampled) sail_zero64 = sail_zero64).
    apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land (bv_unsigned (sail_mip_with_signals sampled)) 0 = 0).
    apply Z.land_0_r. }
  assert (Hpending : neq_vec
    (and_vec (sail_mip_with_signals sampled) (ST.register_lookup r_mie s)) sail_zero64 = false).
  { rewrite Hmie, Hand. reflexivity. }
  exact (scalar_exact_board_wfi_idle_phases_from_pending i s mem info
    Hexit Htick HS Hwaiting Hpending).
Qed.

Theorem scalar_exact_board_wfi_waiting_phases_from_state i s mem info :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  scalar_exact_board_wfi_idle_round_phases i s mem \/
  scalar_exact_board_wfi_wake_round_phases i s mem.
Proof.
  intros Hexit Htick HS Hwaiting Htrigger.
  destruct (neq_vec (and_vec
    (sail_mip_with_signals (sample_retirement_state (sail_mip_before_callback s)))
    (ST.register_lookup r_mie s)) sail_zero64) eqn:Hpending.
  - right. exact (scalar_exact_board_wfi_wake_phases_from_pending i s mem info
      Hexit Htick HS Hwaiting Htrigger Hpending).
  - left. exact (scalar_exact_board_wfi_idle_phases_from_pending i s mem info
      Hexit Htick HS Hwaiting Hpending).
Qed.
