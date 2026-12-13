(** * Registers preserved by actual scalar-board event traces *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamWriteAdapter
  FenceEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardClockSchedule.

Definition sail_event_preserves_register (q : ST.register) (event : SailEvent) : Prop :=
  match event with
  | SI.IEvent (SI.RegWrite r _ _) _ => q <> r
  | _ => True
  end.

Local Lemma scalar_board_effect_preserves_register board q T
    (effect : SI.outcome (fun _ => ST.exception) T) answer s mem s' mem' :
  sail_event_preserves_register q (SI.IEvent effect answer) ->
  sail_scalar_physical_effects board T effect (s, mem) = Some (answer, (s', mem')) ->
  ST.register_lookup q s' = ST.register_lookup q s.
Proof.
  intros Hframe Hhandle.
  destruct effect;
    cbn [sail_event_preserves_register sail_scalar_physical_effects
      sail_physical_effects with_registers_and_bus] in Hframe, Hhandle;
    try discriminate; try solve [inversion Hhandle; reflexivity].
  all: repeat match type of Hhandle with
  | context [match ?observed with _ => _ end] => destruct observed in Hhandle
  | context [if ?decision then _ else _] => destruct decision in Hhandle
  end; try discriminate; inversion Hhandle; subst; try reflexivity.
  apply register_lookup_set_other. now apply register_beq_false_of_neq.
Qed.

Theorem sail_scalar_trace_preserves_register board q A (program : ST.M A)
    initial answer final trace :
  sail_run (sail_scalar_physical_effects board) program initial answer final trace ->
  Forall (sail_event_preserves_register q) trace ->
  ST.register_lookup q (fst final) = ST.register_lookup q (fst initial).
Proof.
  induction 1 as [out state |T effect next state event mid out final trace Hhandle Hrun IH].
  - reflexivity.
  - intro Hframe. inversion Hframe as [|? ? Hhead Htail]; subst.
    rewrite (IH Htail).
    destruct state as [s mem], mid as [sm mm]. cbn.
    exact (scalar_board_effect_preserves_register board q T effect event s mem sm mm Hhead Hhandle).
Qed.

Theorem sail_scalar_trace_preserves_counter_filters board A (program : ST.M A)
    s mem answer s' mem' trace :
  sail_run (sail_scalar_physical_effects board) program (s, mem) answer (s', mem') trace ->
  Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mcyclecfg)) trace ->
  Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.minstretcfg)) trace ->
  scalar_board_counter_filter_frame s s'.
Proof.
  intros Hrun Hcycle Hretire. split.
  - exact (sail_scalar_trace_preserves_register board _ _ _ _ _ _ _ Hrun Hcycle).
  - exact (sail_scalar_trace_preserves_register board _ _ _ _ _ _ _ Hrun Hretire).
Qed.
