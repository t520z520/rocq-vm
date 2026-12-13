(** * Trace conditions that carry the PMP slot 16 guard from reset *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus FenceEquiv
  SailScalarPhysicalBus RamWriteAdapter SailBoardInputs MacroSchedule PmpEquivTor
  ScalarAccessBoardTraceRegisterFrame ScalarAccessPmpSlot16
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma.

Open Scope Z_scope.

Local Definition cfg_register := ST.R_vector_64_bitvector_8 ST.pmpcfg_n.

Definition scalar_pmp_slot16_event_safe (event : SailEvent) : Prop :=
  match event with
  | SI.IEvent (SI.RegWrite r _ value) _ =>
    match r as reg return ST.type_of_register reg -> Prop with
    | ST.R_vector_64_bitvector_8 ST.pmpcfg_n =>
      fun v => Sail.pmpTORLocked (Values.vec_access_dec v 16) = false
    | _ => fun _ => True
    end value
  | _ => True
  end.

Local Lemma scalar_pmp_slot16_effect_safe board T
    (effect : SI.outcome (fun _ => ST.exception) T) answer s mem s' mem' :
  scalar_pmp_slot16_event_safe (SI.IEvent effect answer) ->
  sail_scalar_physical_effects board T effect (s, mem) = Some (answer, (s', mem')) ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_not_tor_locked s'.
Proof.
  intros Hsafe Hhandle Hbefore.
  destruct effect;
    cbn [sail_scalar_physical_effects sail_physical_effects with_registers_and_bus] in Hhandle;
    try discriminate; try solve [inversion Hhandle; assumption].
  all: repeat match type of Hhandle with
  | context [match ?observed with _ => _ end] => destruct observed in Hhandle
  | context [if ?decision then _ else _] => destruct decision in Hhandle
  end; try discriminate; inversion Hhandle; subst; try assumption.
  unfold scalar_pmp_slot16_not_tor_locked, sail_pmpcfg in *.
  change cfg_register with (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) in *.
  destruct (ST.register_beq cfg_register reg) eqn:Hreg.
  - apply register_beq_true_eq in Hreg. subst reg.
    rewrite register_lookup_set_same. exact Hsafe.
  - now rewrite register_lookup_set_other.
Qed.

Theorem sail_scalar_trace_preserves_pmp_slot16 board A (program : ST.M A)
    initial answer final trace :
  sail_run (sail_scalar_physical_effects board) program initial answer final trace ->
  Forall scalar_pmp_slot16_event_safe trace ->
  scalar_pmp_slot16_not_tor_locked (fst initial) ->
  scalar_pmp_slot16_not_tor_locked (fst final).
Proof.
  induction 1 as [out state |T effect next state event mid out final trace Hhandle Hrun IH].
  - auto.
  - intros Hsafe Hbefore. inversion Hsafe as [|? ? Hhead Htail]; subst.
    apply IH; [exact Htail|].
    destruct state as [s mem], mid as [sm mm]. cbn in *.
    exact (scalar_pmp_slot16_effect_safe board T effect event s mem sm mm Hhead Hhandle Hbefore).
Qed.

Theorem scalar_exact_board_schedule_preserves_pmp_slot16 ram_size admissible
    s mem inputs boundaries sf memf :
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    admissible s mem inputs boundaries sf memf ->
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_not_tor_locked sf.
Proof.
  induction 1 as [s mem | s mem i waiting si mi trace inputs boundaries sf mf Hadmit Hrun Hrest IH].
  - auto.
  - intros Hsafe Hbefore. inversion Hsafe as [|? ? Hhead Htail]; subst.
    apply IH; [exact Htail|].
    unfold sail_macro_step in Hrun.
    exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Hhead Hbefore).
Qed.

Corollary scalar_exact_board_schedule_preserves_pmp_slot16_from_reset ram_size
    admissible mem inputs boundaries sf memf :
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    admissible (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size))
    mem inputs boundaries sf memf ->
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries ->
  scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros Hschedule Hsafe.
  eapply scalar_exact_board_schedule_preserves_pmp_slot16; [exact Hschedule|exact Hsafe|].
  apply scalar_pmp_slot16_not_tor_locked_exact_board_reset.
Qed.

Theorem scalar_exact_board_schedule_discharge_pmp_slot16 ram_size admissible
    s mem inputs boundaries sf memf :
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    (fun i st m => scalar_pmp_slot16_not_tor_locked st -> admissible i st m)
    s mem inputs boundaries sf memf ->
  Forall (fun boundary => Forall scalar_pmp_slot16_event_safe (snd boundary)) boundaries ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_macro_schedule (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    admissible s mem inputs boundaries sf memf.
Proof.
  induction 1 as [s mem | s mem i waiting si mi trace inputs boundaries sf mf Hadmit Hrun Hrest IH].
  - constructor.
  - intros Hsafe Hbefore. inversion Hsafe as [|? ? Hhead Htail]; subst.
    econstructor.
    + exact (Hadmit Hbefore).
    + exact Hrun.
    + apply IH; [exact Htail|].
      unfold sail_macro_step in Hrun.
      exact (sail_scalar_trace_preserves_pmp_slot16 _ _ _ _ _ _ _ Hrun Hhead Hbefore).
Qed.
