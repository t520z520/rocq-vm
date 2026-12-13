From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.

Definition read_event_agrees left right (e : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match e with
  | SI.IEvent (SI.RegRead r _) _ =>
    ST.register_lookup r left = ST.register_lookup r right
  | _ => False
  end.

Lemma replay_register_reads {A} (m : ST.M A) left result final tr :
  sail_run (with_registers reject_effects) m left result final tr ->
  forall right, Forall (read_event_agrees left right) tr ->
  sail_run (with_registers reject_effects) m right result right tr.
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH];
    intros right Hfor; [constructor |].
  inversion Hfor as [|event tail Hread Htail]; subst event tail.
  destruct oc; cbn [read_event_agrees] in Hread; try contradiction.
  cbn [with_registers] in Hhandle. injection Hhandle as <- <-.
  eapply SailRunNext.
  - cbn [with_registers]. now rewrite <- Hread.
  - apply IH. exact Htail.
Qed.

Local Definition cebreak_prefix_bits : word16 := Z_to_bv 16 0x9002.
Local Definition cebreak_decoder_state :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.
Local Definition cebreak_decoder_run :=
  run_sail 32 (with_registers reject_effects)
    (Sail.ext_decode_compressed cebreak_prefix_bits) cebreak_decoder_state.
Local Definition cebreak_decoder_trace :=
  match cebreak_decoder_run with inl (_,_,tr) => tr | inr _ => [] end.

Local Lemma cebreak_decoder_fixture :
  cebreak_decoder_run =
    inl (ST.C_EBREAK tt, cebreak_decoder_state, cebreak_decoder_trace).
Proof. vm_compute. reflexivity. Qed.

Local Definition reads_only_misa (e : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match e with SI.IEvent (SI.RegRead r _) _ => r = sail_r_misa | _ => False end.

Local Lemma cebreak_decoder_reads_only_misa :
  Forall reads_only_misa cebreak_decoder_trace.
Proof. vm_compute. repeat constructor. Qed.

Theorem sail_decode_c_ebreak_configured s :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed cebreak_prefix_bits) s (ST.C_EBREAK tt) s tr.
Proof.
  intro Hmisa. exists cebreak_decoder_trace.
  eapply replay_register_reads.
  - exact (run_sail_sound _ _ _ _ _ _ _ cebreak_decoder_fixture).
  - eapply Forall_impl; [|apply cebreak_decoder_reads_only_misa].
    intros [T oc ans] Hread. destruct oc; cbn in *; try contradiction.
    rewrite Hread. unfold cebreak_decoder_state.
    now rewrite register_lookup_set_same, Hmisa.
Qed.
