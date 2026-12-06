(** * Package scalar board RAM macro outcomes as composable boundaries *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundary ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip SailMacro SailPhysicalBus SailRun SailBoardInputs
  SailScalarPhysicalBus MacroSchedule ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Section BoardComposition.
Context `{board_floats : FloatOps}.

(** A successful source RAM macro contributes both its real system schedule and
    a boundary-preserving postlude. The latter is assembled from the same
    relation, cache, configuration, and software-MIP results exported by the
    concrete Bare and paged LOAD/STORE wrappers. *)
Record scalar_board_macro_result (board : VirtBoardConfig)
    (sys : SysState) (h : HartState) (s : ST.regstate)
    (sys' : SysState) (h' : HartState) (s' : ST.regstate) : Prop := {
  scalar_macro_schedule :
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys';
  scalar_macro_boundary :
    R_scalar_board_boundary sys h s -> R_scalar_board_boundary sys' h' s'
}.

Theorem scalar_board_macro_result_from_ram_postlude board sys h s h' s' ram' :
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram') in
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys' ->
  hart_sbuf h' = [] ->
  R_hart h' s' ->
  R_sail_board_devices sys' s' ->
  R_scalar_direct_translation_cache (hart_tlb h') s' ->
  scalar_board_controls_preserved s s' ->
  scalar_mip_software_frame (hart_csr h') s' ->
  scalar_board_macro_result board sys h s sys' h' s'.
Proof.
  intros sys' Hschedule Hbuf Hhart Hdevices Hcache Hcontrols Hmip.
  constructor; [exact Hschedule|].
  intro Hboundary.
  eapply scalar_board_boundary_after_ram_step; eassumption.
Qed.

(** A wrapped scalar instruction carries a generated Sail execution and a
    routed source schedule over the same before/after board states. The output
    fields mirror the successful RAM wrappers, so callers can package each
    checked LOAD or STORE without restating its instruction-specific proof. *)
Record scalar_board_macro_execution (board : VirtBoardConfig) (step_no : Z)
    (sys : SysState) (h : HartState) (s : ST.regstate)
    (sys' : SysState) (h' : HartState) (s' : ST.regstate) : Prop := {
  scalar_macro_execution_schedule :
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys';
  scalar_macro_execution_sail :
    exists waiting trace, sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s'
      (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys'))
      trace;
  scalar_macro_execution_boundary :
    R_scalar_board_boundary sys h s -> R_scalar_board_boundary sys' h' s'
}.

Theorem scalar_board_macro_execution_from_clocked_ram_postlude board step_no sys h s h' s'
    ram' waiting trace :
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram') in
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys' ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s'
    (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) trace ->
  hart_sbuf h' = [] ->
  R_hart h' s' ->
  R_sail_board_devices sys' s' ->
  R_scalar_direct_translation_cache (hart_tlb h') s' ->
  scalar_board_controls_preserved s s' ->
  scalar_mip_software_frame (hart_csr h') s' ->
  scalar_board_macro_execution board step_no sys h s sys' h' s'.
Proof.
  intros sys' Hschedule Hsail Hbuf Hhart Hdevices Hcache Hcontrols Hmip.
  refine {| scalar_macro_execution_schedule := Hschedule;
    scalar_macro_execution_sail := ex_intro _ waiting (ex_intro _ trace Hsail) |}.
  intro Hboundary.
  eapply scalar_board_boundary_after_ram_step; eassumption.
Qed.

Theorem scalar_board_macro_execution_from_ram_postlude board step_no sys h s h' s'
    ram' trace :
  let sys' := scalar_source_board_tick (scalar_source_board h' sys ram') in
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys' ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false s'
    (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) trace ->
  hart_sbuf h' = [] ->
  R_hart h' s' ->
  R_sail_board_devices sys' s' ->
  R_scalar_direct_translation_cache (hart_tlb h') s' ->
  scalar_board_controls_preserved s s' ->
  scalar_mip_software_frame (hart_csr h') s' ->
  scalar_board_macro_execution board step_no sys h s sys' h' s'.
Proof.
  intros sys' Hschedule Hsail Hbuf Hhart Hdevices Hcache Hcontrols Hmip.
  exact (scalar_board_macro_execution_from_clocked_ram_postlude board step_no sys h s h' s'
    ram' false trace Hschedule Hsail Hbuf Hhart Hdevices Hcache Hcontrols Hmip).
Qed.

(** Inductive finite executions advance the generated macro step number once
    per board macro. Every element carries both the source
    route and the matching Sail macro run; boundary invariants connect them. *)
Inductive scalar_board_macro_execution_chain (board : VirtBoardConfig) :
    Z -> SysState -> HartState -> ST.regstate ->
    SysState -> HartState -> ST.regstate -> Prop :=
| scalar_board_macro_chain_nil step_no sys h s :
    scalar_board_macro_execution_chain board step_no sys h s sys h s
| scalar_board_macro_chain_cons step_no sys h s sys1 h1 s1 sys2 h2 s2 :
    scalar_board_macro_execution board step_no sys h s sys1 h1 s1 ->
    scalar_board_macro_execution_chain board (step_no + 1) sys1 h1 s1 sys2 h2 s2 ->
    scalar_board_macro_execution_chain board step_no sys h s sys2 h2 s2.

Theorem scalar_board_macro_execution_chain_sound board step_no sys h s sys' h' s' :
  scalar_board_macro_execution_chain board step_no sys h s sys' h' s' ->
  R_scalar_board_boundary sys h s ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys' /\
  R_scalar_board_boundary sys' h' s'.
Proof.
  intros Hchain. induction Hchain; intro Hboundary.
  - split; [apply rt_refl|exact Hboundary].
  - destruct H as [Hhead_schedule Hhead_sail Hhead_boundary].
    pose proof (Hhead_boundary Hboundary) as Hboundary1.
    destruct (IHHchain Hboundary1) as [Htail Hboundary2].
    split.
    + eapply rt_trans; [exact Hhead_schedule|exact Htail].
    + exact Hboundary2.
Qed.

(** A checked board chain supplies an actual generated schedule whose clock
    inputs match the preceding related device state at every round. *)
Theorem scalar_board_macro_execution_chain_sail_schedule board step_no sys h s sys' h' s' :
  scalar_board_macro_execution_chain board step_no sys h s sys' h' s' ->
  R_scalar_board_boundary sys h s ->
  exists inputs boundaries,
    sail_macro_schedule (sail_scalar_physical_effects board)
      (fun input registers _ => macro_clock_inputs_agree input registers)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      inputs boundaries s' (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')).
Proof.
  induction 1 as [step_no sys h s | step_no sys h s sys1 h1 s1 sys2 h2 s2 Hhead Hrest IH];
    intro Hboundary.
  - exists [], []. constructor.
  - destruct Hhead as [_ (waiting & trace & Hrun) Hrelated].
    destruct (IH (Hrelated Hboundary)) as (inputs & boundaries & Htail).
    set (input := {| input_irqs := derive_irqs board sys 0;
      input_mtime := clint_mtime (sys_clint sys); input_step_no := step_no;
      input_exit_wait := false; input_tick := fun _ => true |}).
    assert (Hclock : macro_clock_inputs_agree input s).
    { split; [intros []; reflexivity|]. symmetry.
      exact (R_clint_mtime _ _
        (sail_board_clint_agrees _ _ (scalar_boundary_devices_related _ _ _ Hboundary))). }
    exists (input :: inputs), ((waiting, s1, mkSailPhysicalMemory (sys_rom sys1) (sys_ram sys1),
      trace) :: boundaries).
    eapply SailScheduleNext; [exact Hclock|exact Hrun|exact Htail].
Qed.

(** Compose two checked instruction wrappers. Their exact macro trace and
    device effects are proved by the wrappers; this result composes the
    resulting real source schedules and carries the boundary to step two. *)
Theorem scalar_board_macro_results_compose board
    sys0 h0 s0 sys1 h1 s1 sys2 h2 s2 :
  R_scalar_board_boundary sys0 h0 s0 ->
  scalar_board_macro_result board sys0 h0 s0 sys1 h1 s1 ->
  scalar_board_macro_result board sys1 h1 s1 sys2 h2 s2 ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys0 sys2 /\
  R_scalar_board_boundary sys2 h2 s2.
Proof.
  intros Hboundary Hstep1 Hstep2.
  destruct Hstep1 as [Hschedule1 Hboundary1].
  destruct Hstep2 as [Hschedule2 Hboundary2].
  split.
  - eapply rt_trans; eassumption.
  - apply Hboundary2, Hboundary1. exact Hboundary.
Qed.

End BoardComposition.
