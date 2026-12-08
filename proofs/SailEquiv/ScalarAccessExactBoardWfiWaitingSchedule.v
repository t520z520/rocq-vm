(** * Finite actual WFI schedules that stop on the first sampled wake *)
From Stdlib Require Import List ZArith Relations.Relation_Operators PeanoNat.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SailMacro MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement
  ScheduledOutcomeUniqueness ScalarAccessBoardExactPmaBoundary
  ScalarAccessSourceBoardMacro ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiWaitingRound ScalarAccessExactBoardWfiIdleSuffix.

Import ListNotations.
Open Scope Z_scope.

Section SourceWaitingSchedule.
Context `{FloatOps} (ram_size : Z).
Let board := sail_rva20s64_board_config ram_size.

Inductive scalar_exact_board_source_waiting_schedule :
    SysState -> HartState -> list macro_input -> list HartOutcome ->
    SysState -> HartState -> Prop :=
| ScalarSourceWaitingDone sys h :
    scalar_exact_board_source_waiting_schedule sys h [] [] sys h
| ScalarSourceWaitingNext sys h step_no outcome next h' inputs labels sysf hf :
    hart_wait h = true ->
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation outcome []) h' (sys_ram sys) ->
    next = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) ->
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys next ->
    scalar_exact_board_source_waiting_schedule next h' inputs labels sysf hf ->
    scalar_exact_board_source_waiting_schedule sys h
      (sail_board_macro_input ram_size sys step_no false :: inputs) (outcome :: labels) sysf hf.

End SourceWaitingSchedule.

Theorem scalar_exact_board_source_waiting_schedule_physical_state `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  sys_clint sysf = Nat.iter (length inputs) clint_tick (sys_clint sys) /\
  sys_rom sysf = sys_rom sys /\ sys_ram sysf = sys_ram sys.
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwait Hstep Hendpoint Hsource Htail IH].
  - repeat split; reflexivity.
  - destruct IH as (Hclint & Hrom & Hram).
    rewrite Hclint, Hrom, Hram, Hendpoint.
    split; [|now split].
    cbn [length]. rewrite Nat.iter_succ_r. reflexivity.
Qed.

Fixpoint scalar_wfi_sampled_times (count : nat) (clint : ClintState) : list word64 :=
  match count with
  | O => []
  | S remaining => clint_mtime clint :: scalar_wfi_sampled_times remaining (clint_tick clint)
  end.

Theorem scalar_exact_board_source_waiting_schedule_sampled_times `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  map input_mtime inputs = scalar_wfi_sampled_times (length inputs) (sys_clint sys).
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwait Hstep Hendpoint Hsource Htail IH].
  - reflexivity.
  - change (clint_mtime (sys_clint sys) :: map input_mtime inputs =
      clint_mtime (sys_clint sys) :: scalar_wfi_sampled_times (length inputs) (clint_tick (sys_clint sys))).
    now rewrite IH, Hendpoint.
Qed.

Theorem scalar_exact_board_wfi_waiting_schedule_preserves_slot16
    `{FloatOps} ram_size fuel sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = true ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists inputs rounds labels sysf hf sf,
    sail_schedule_outcomes (sail_scalar_physical_effects board) s mem inputs rounds labels /\
    scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
    R_scalar_exact_board_boundary ram_size sysf hf sf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    scalar_pmp_slot16_not_tor_locked sf /\
    map input_step_no inputs = scalar_wfi_idle_step_numbers (length inputs) step_no /\
    (length inputs <= fuel)%nat /\
    (length inputs = fuel \/ hart_wait hf = false) /\
    exists idle_count,
      labels = repeat HWfiIdle idle_count ++ (if hart_wait hf then [] else [HWfiWake]).
Proof.
  revert sys h s step_no.
  induction fuel as [|fuel IH]; intros sys h s step_no board mem Hboundary Hwait Hslot.
  - exists [], [], [], sys, h, s.
    split; [constructor|]. split; [constructor|]. split; [apply rt_refl|].
    split; [exact Hboundary|]. split; [constructor|].
    split; [exact Hslot|]. split; [reflexivity|]. split; [apply Nat.le_refl|].
    split; [now left|]. exists O. now rewrite Hwait.
  - set (i := sail_board_macro_input ram_size sys step_no false).
    set (pending := pending_interrupts (hart_csr h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))).
    set (wake := bool_decide (pending <> Z_to_bv 64 0)).
    destruct (scalar_exact_board_wfi_waiting_round_preserves_slot16
      ram_size sys h s step_no Hboundary Hwait Hslot)
      as (sys' & h' & s' & trace & Hrun & Hlabel & Hhart_step & Hsteps & Hrelated
        & Hendpoint & Hmem & Hwait' & Hsafe & Hslot').
    change (sail_macro_step (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem (negb wake) s' mem trace) in Hrun.
    change (sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      (input_step_no i) (input_exit_wait i) s mem (negb wake) trace
      (if wake then HWfiWake else HWfiIdle)) in Hlabel.
    change (hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation (if wake then HWfiWake else HWfiIdle) []) h' (sys_ram sys)) in Hhart_step.
    change (hart_wait h' = negb wake) in Hwait'.
    destruct wake eqn:Hwake.
    + exists [i], [(false,s',mem,trace)], [HWfiWake], sys', h', s'.
      split.
      { econstructor; [exact Hrun|exact Hlabel|constructor]. }
      split; [econstructor; [exact Hwait|exact Hhart_step|exact Hendpoint|exact Hsteps|constructor]|].
      split; [exact Hsteps|]. split; [exact Hrelated|].
      split; [constructor; [exact Hsafe|constructor]|].
      split; [exact Hslot'|]. split; [reflexivity|].
      split; [exact (proj1 (Nat.succ_le_mono O fuel) (Nat.le_0_l fuel))|].
      split; [right; exact Hwait'|]. exists O. now rewrite Hwait'.
    + destruct (IH sys' h' s' (step_no + 1) Hrelated Hwait' Hslot')
        as (inputs & rounds & labels & sysf & hf & sf & Htail & Hmatched & Hsuffix
          & Hrelf & Htrace & Hslotf & Hnumbers & Hbound & Hstop & idle_count & Hlabels).
      rewrite Hmem in Htail.
      exists (i :: inputs), ((true,s',mem,trace) :: rounds), (HWfiIdle :: labels), sysf, hf, sf.
      split; [econstructor; [exact Hrun|exact Hlabel|exact Htail]|].
      split; [econstructor; [exact Hwait|exact Hhart_step|exact Hendpoint|exact Hsteps|exact Hmatched]|].
      split; [eapply rt_trans; eassumption|]. split; [exact Hrelf|].
      split; [now constructor|]. split; [exact Hslotf|].
      split.
      { change (step_no :: map input_step_no inputs =
          step_no :: scalar_wfi_idle_step_numbers (length inputs) (step_no + 1)).
        now rewrite Hnumbers. }
      split; [exact (proj1 (Nat.succ_le_mono (length inputs) fuel) Hbound)|].
      split.
      { destruct Hstop as [Hlength | Hawake].
        - left. exact (f_equal S Hlength).
        - right. exact Hawake. }
      exists (S idle_count). simpl. now rewrite Hlabels.
Qed.
