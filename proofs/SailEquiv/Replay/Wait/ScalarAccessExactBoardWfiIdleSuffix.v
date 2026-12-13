(** * Any finite number of unforced WFI idle rounds with interrupts disabled *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs MacroSchedule ScheduledOutcomeUniqueness
  ClockBridge IrqEquivUpdateFull
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaWfiIdle
  ScalarAccessSourceBoardMacro.

Import ListNotations.
Open Scope Z_scope.

Fixpoint scalar_wfi_idle_step_numbers (count : nat) (start : Z) : list Z :=
  match count with
  | O => []
  | S remaining => start :: scalar_wfi_idle_step_numbers remaining (start + 1)
  end.

Theorem scalar_exact_board_wfi_idle_suffix `{FloatOps} ram_size count step_no sys h s :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  csr_mie (hart_csr h) = Z_to_bv 64 0 ->
  exists inputs rounds sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem
      inputs rounds (repeat HWfiIdle count) /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers count step_no /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    hart_wait hf = true /\ csr_mie (hart_csr hf) = Z_to_bv 64 0.
Proof.
  revert step_no sys h s.
  induction count as [|count IH]; intros step_no sys h s board mem Hboundary Hwait Hmie.
  - exists [], [], sys, h, s. split; [constructor|].
    split; [reflexivity|]. split; [apply rt_refl|]. exact (conj Hboundary (conj Hwait Hmie)).
  - assert (Hquiet :
      pending_interrupts (hart_csr h) (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) =
      Z_to_bv 64 0).
    { unfold pending_interrupts. rewrite Hmie.
      apply bv_eq. rewrite bv_and_unsigned.
      change (Z.land (bv_unsigned (get_mip (hart_csr h)
        (derive_irqs board sys 0) (clint_mtime (sys_clint sys)))) 0 = 0).
      apply Z.land_0_r. }
    destruct (scalar_exact_board_wfi_idle_macro ram_size sys h s step_no Hboundary Hwait Hquiet)
      as (tr & _ & Hrun & Hlabel & Hsource & Hnext).
    set (h' := tick_waiting_hart h) in *.
    set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))) in *.
    set (s' := tick_clock_state (sample_retirement_state (sail_mip_before_callback s))) in *.
    assert (Hwait' : hart_wait h' = true) by exact Hwait.
    assert (Hmie' : csr_mie (hart_csr h') = Z_to_bv 64 0) by exact Hmie.
    destruct (IH (step_no + 1) sys' h' s' Hnext Hwait' Hmie')
      as (inputs & rounds & sysf & hf & sf & Hsuffix & Hnumbers & Hsteps & Hfinal & Hfinal_wait & Hfinal_mie).
    exists (sail_board_macro_input ram_size sys step_no false :: inputs),
      ((true, s', mem, tr) :: rounds), sysf, hf, sf.
    split.
    + econstructor; [exact Hrun|exact Hlabel|exact Hsuffix].
    + split.
      * change (step_no :: map input_step_no inputs =
          step_no :: scalar_wfi_idle_step_numbers count (step_no + 1)).
        now rewrite Hnumbers.
      * split.
        -- eapply rt_trans; eassumption.
        -- exact (conj Hfinal (conj Hfinal_wait Hfinal_mie)).
Qed.
