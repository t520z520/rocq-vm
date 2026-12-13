(** * Relate a sampled Sail wake decision to exact-board schedule replay *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule RamWriteAdapter ClockBridge
  HartStateEquiv IrqEquivTimerProfile IrqEquivSelect IrqEquivSourceMipBridge IrqEquivUpdateFull
  SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessWfiWakeDecision ScalarAccessSampledNoIrq
  ScalarAccessBoardReplay ScalarAccessBoardRelatedReplay ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaWfiIdleReplay ScalarAccessBoardExactPmaWfiWake.

Open Scope Z_scope.

Lemma scalar_exact_board_sampled_wake_agrees ram_size sys h s wake trace :
  let board := sail_rva20s64_board_config ram_size in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled wake sampled trace ->
  bool_decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) <> Z_to_bv 64 0) = wake.
Proof.
  intros board sampled Hboundary Hprobe.
  destruct (scalar_exact_board_sampled_fetch_inputs ram_size sys h s 0 false Hboundary)
    as (_ & Hinputs & Hmask & Hsample & _ & _ & _ & Hmisa).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled))
    (MachineWord.N_to_word 1 1) = true) by (unfold sampled; rewrite Hmisa; reflexivity).
  assert (Hsample_inputs : source_sail_mip_boundary (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) sampled).
  { apply scalar_sample_retirement_mip_boundary. exact Hinputs. }
  assert (Hsample_mask : six_irq_mask (sail_mip_raw sampled)).
  { unfold sail_mip_raw, sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_wfi_should_wake_matches_pending reject_effects h sampled
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) Hsample HS Hsample_inputs Hsample_mask)
    as (t_wake & Hwake).
  exact (proj1 (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hwake Hprobe)).
Qed.

Definition scalar_exact_board_wfi_wake_admissible i (s : ST.regstate) (_ : SailPhysicalMemory) : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_clock_inputs_agree i s /\
  (exists info, sail_hart_state s = ST.HART_WAITING (ST.WAIT_WFI, info)) /\
  exists trace, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled true sampled trace.

Theorem scalar_exact_board_wfi_wake_from_admissible `{FloatOps} ram_size i sys h s :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  R_scalar_exact_board_boundary ram_size sys h s ->
  scalar_exact_board_wfi_wake_admissible i s mem ->
  exists sys' h' s' trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true) s mem false s'
      (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) trace /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s mem false trace HWfiWake /\
    R_scalar_exact_board_boundary ram_size sys' h' s'.
Proof.
  intros board mem handle Hboundary (_ & _ & [info Hwaiting] & probe & Hprobe).
  pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hwait_rel.
  assert (Hwait : hart_wait h = true).
  { apply (proj2 (proj1 Hwait_rel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
  pose proof (scalar_exact_board_sampled_wake_agrees ram_size sys h s true probe Hboundary Hprobe)
    as Hdecision.
  apply bool_decide_eq_true_1 in Hdecision.
  destruct (scalar_exact_board_wfi_wake_macro ram_size sys h s (input_step_no i)
    Hboundary Hwait Hdecision) as (trace & _ & Hrun & Houtcome & Hschedule & Hnext).
  eexists _, _, _, trace. exact (conj Hschedule (conj Hrun (conj Houtcome Hnext))).
Qed.

Theorem scalar_exact_board_wfi_wake_matches_actual `{FloatOps}
    ram_size i sys h s waiting s' mem' trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  R_scalar_exact_board_boundary ram_size sys h s ->
  scalar_exact_board_wfi_wake_admissible i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting s' mem' trace ->
  exists sys' h',
    waiting = false /\ mem' = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i) s mem waiting trace HWfiWake /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary ram_size sys' h' s'.
Proof.
  intros board mem handle Hboundary Hadmissible Hactual.
  destruct (scalar_exact_board_wfi_wake_from_admissible ram_size i sys h s Hboundary Hadmissible)
    as (sys' & h' & final & canonical & Hsource & Hrun & Houtcome & Hnext).
  destruct Hadmissible as (Hexit & [Htick _] & _ & _).
  assert (Hmatching : sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false final (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) canonical).
  { rewrite Hexit. now apply ScalarAccessBoardReplay.scalar_board_run_with_clock_policy. }
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmatching)
    as (Hwaiting & -> & Hmem & ->).
  exists sys', h'. split; [exact Hwaiting|]. split; [exact Hmem|].
  split; [now rewrite Hexit, Hwaiting|]. now split.
Qed.

Definition scalar_exact_board_wfi_admissible i s mem : Prop :=
  or (scalar_exact_board_wfi_idle_admissible i s mem) (scalar_exact_board_wfi_wake_admissible i s mem).

(** The waiting suffix may contain any number of idle rounds, followed
    by a wake if the sampled interrupt state requests it. *)
Theorem realize_exact_board_wfi_schedule `{FloatOps} ram_size s mem inputs boundaries sf memf :
  let board := sail_rva20s64_board_config ram_size in
  sail_macro_schedule (sail_scalar_physical_effects board) scalar_exact_board_wfi_admissible
    s mem inputs boundaries sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    R_scalar_exact_board_boundary ram_size sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board (R_scalar_exact_board_boundary ram_size)
        sys h s inputs boundaries sysf hf /\
      R_scalar_exact_board_boundary ram_size sysf hf sf /\
      memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros board. apply (realize_covered_sail_board_schedule_related board
    (R_scalar_exact_board_boundary ram_size) scalar_exact_board_wfi_admissible).
  intros i sys h s0 waiting s' mem' trace Hboundary [Hidle|Hwake] _.
  - destruct (scalar_exact_board_wfi_idle_from_admissible ram_size i sys h s0 Hboundary Hidle)
      as (sys1 & h1 & final & tr & Hsource & Hrun & _ & Hnext).
    destruct Hidle as (Hexit & [Htick _] & _ & _).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, true, tr. exact (conj Hsource (conj Hrun Hnext)).
  - destruct (scalar_exact_board_wfi_wake_from_admissible ram_size i sys h s0 Hboundary Hwake)
      as (sys1 & h1 & final & tr & Hsource & Hrun & _ & Hnext).
    destruct Hwake as (Hexit & [Htick _] & _ & _).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, tr. exact (conj Hsource (conj Hrun Hnext)).
Qed.
