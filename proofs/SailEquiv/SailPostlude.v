From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.
From RocqVMProofs.SailEquiv Require ClockBridge PCBridge XRegBridge.

Open Scope Z_scope.

(* The active-hart postlude dispatches events and retires trigger bookkeeping.
   This file isolates that fragment from try_step, below the instruction body
   and the counter suffix handled by ClockBridge.v.  It deliberately does not
   reproduce update_mip or any CSR write semantics. *)

Definition sail_written_event_index_reg : ST.register :=
  ST.R_option_tuple__range_3_31_event_csr ST.written_event_index.

Definition sail_written_trigger_index_reg : ST.register :=
  ST.R_option_tuple__range_0_0_tdata ST.written_trigger_index.

Definition sail_mip_reg : ST.register := ST.R_bitvector_64 ST.mip.
Definition sail_misa_reg : ST.register := ST.R_bitvector_64 ST.misa.
Local Definition sail_mcycle_reg := ClockBridge.sail_mcycle_reg.
Local Definition sail_mtime_reg := ClockBridge.sail_mtime_reg.
Definition sail_pc_reg : ST.register := ST.R_bitvector_64 ST.PC.
Local Definition sail_priv_reg := ClockBridge.sail_priv_reg.

(* Sdtrig is disabled in config/rocq-hart.json.  This is a closed extension
   query, so a targeted evaluation is small and does not inspect state. *)
Lemma sail_sdtrig_disabled :
  Sail.currentlyEnabled ST.Ext_Sdtrig = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Definition sail_hart_state_reg : ST.register := ST.R_HartState ST.hart_state.

(* The Retire_Success branch of try_step checks that the hart is active and
   then runs the instruction-count trigger check. It cannot change state
   when Sdtrig is disabled. *)
Definition sail_check_active_retirement (priv : ST.Privilege) (reentrant : bool) : ST.M unit :=
  ST.Defs.bind (ST.Defs.read_reg sail_hart_state_reg) (fun hs =>
    ST.Defs.bind (ST.Defs.assert_exp (Sail.hart_is_active hs) "postlude/step.sail:314.39-314.40")
      (fun _ => Sail.match_icount_triggers priv reentrant)).

Lemma sail_match_icount_triggers_disabled priv reentrant :
  Sail.match_icount_triggers priv reentrant = ST.returnM tt.
Proof.
  unfold Sail.match_icount_triggers. rewrite sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac reduce_fragment :=
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind
       ST.Defs.and_boolM ST.Defs.or_boolM ST.Defs.returnm ST.returnM
       ST.Defs.read_reg ST.Defs.write_reg ST.not negb].

Lemma sail_read_reg_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  reduce_fragment. reflexivity.
Qed.

Lemma sail_return_runs fallback s {A : Type} (v : A) :
  exists tr, sail_run (with_registers fallback) (ST.returnM v) s v s tr.
Proof.
  eexists. exact (@SailRunRet ST.regstate (with_registers fallback) A v s).
Qed.

Lemma sail_check_active_retirement_exact fallback s priv reentrant :
  ST.register_lookup sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  exists tr, sail_run (with_registers fallback) (sail_check_active_retirement priv reentrant)
    s tt s tr.
Proof.
  intro Hactive. unfold sail_check_active_retirement.
  destruct (sail_read_reg_runs fallback s sail_hart_state_reg) as [tr Hread].
  exists (tr ++ []).
  eapply sail_run_bind; [exact Hread |].
  rewrite Hactive, sail_match_icount_triggers_disabled. constructor.
Qed.

Lemma sail_dispatch_events_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.dispatch_events tt)
    s tt s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  unfold Sail.dispatch_events. reduce_fragment. reflexivity.
Qed.

Lemma sail_clear_written_event_index_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.clear_written_event_index tt)
    s tt (ST.register_set sail_written_event_index_reg None s) tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  unfold Sail.clear_written_event_index. reduce_fragment. reflexivity.
Qed.

(* With Sdtrig disabled, update_triggers still reads the pending trigger
   index and asserts that it is empty.  The latter is a real boundary
   premise: disabled extensions may leave bookkeeping untouched, but the
   generated guard requires the index to be None. *)
Lemma sail_update_triggers_disabled_runs fallback s
    (Hnone : ST.register_lookup sail_written_trigger_index_reg s = None) :
  exists tr, sail_run (with_registers fallback) (Sail.update_triggers tt)
    s tt s tr.
Proof.
  unfold Sail.update_triggers. rewrite sail_sdtrig_disabled.
  destruct (sail_read_reg_runs fallback s sail_written_trigger_index_reg)
    as [tr hr].
  exists (tr ++ []).
  eapply sail_run_bind with (tr1 := []) (tr2 := tr ++ []).
  { exact (@SailRunRet ST.regstate (with_registers fallback) bool false s). }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := tr) (tr2 := []).
  { exact hr. }
  rewrite Hnone.
  cbn [Sail.is_none ST.Defs.assert_exp ST.Defs.bind ST.Defs.returnm ST.returnM].
  exact (@SailRunRet ST.regstate (with_registers fallback) unit tt s).
Qed.

(* The dispatch/clear/trigger fragment as it appears in the active postlude.
   This is before ext_post_step_hook and instret_callback, both of which are
   pure in the generated model. *)
Definition sail_postlude_dispatch : ST.M unit :=
  ST.Defs.bind (Sail.dispatch_events tt) (fun _ =>
    ST.Defs.bind (Sail.clear_written_event_index tt) (fun _ =>
      Sail.update_triggers tt)).

Definition sail_postlude_dispatch_state (s : ST.regstate) : ST.regstate :=
  ST.register_set sail_written_event_index_reg None s.

Lemma sail_clear_written_event_index_preserves_trigger s :
  ST.register_lookup sail_written_trigger_index_reg
    (ST.register_set sail_written_event_index_reg None s) =
  ST.register_lookup sail_written_trigger_index_reg s.
Proof.
  apply (register_lookup_set_other sail_written_event_index_reg
    sail_written_trigger_index_reg None s). reflexivity.
Qed.

Theorem sail_postlude_dispatch_exact fallback s
    (Hnone : ST.register_lookup sail_written_trigger_index_reg s = None) :
  exists tr, sail_run (with_registers fallback) sail_postlude_dispatch
    s tt (sail_postlude_dispatch_state s) tr.
Proof.
  destruct (sail_dispatch_events_runs fallback s) as [t1 h1].
  destruct (sail_clear_written_event_index_runs fallback s) as [t2 h2].
  assert (Hnone' : ST.register_lookup sail_written_trigger_index_reg
    (ST.register_set sail_written_event_index_reg None s) = None).
  { rewrite sail_clear_written_event_index_preserves_trigger. exact Hnone. }
  destruct (sail_update_triggers_disabled_runs fallback
    (ST.register_set sail_written_event_index_reg None s) Hnone')
    as [t3 h3].
  exists (t1 ++ (t2 ++ t3)).
  unfold sail_postlude_dispatch, sail_postlude_dispatch_state.
  eapply sail_run_bind with (tr1 := t1) (tr2 := t2 ++ t3).
  { exact h1. }
  cbn beta.
  eapply sail_run_bind with (tr1 := t2) (tr2 := t3).
  { exact h2. }
  cbn beta. exact h3.
Qed.

Lemma sail_postlude_dispatch_state_event_index s :
  ST.register_lookup sail_written_event_index_reg
    (sail_postlude_dispatch_state s) = None.
Proof.
  unfold sail_postlude_dispatch_state.
  apply register_lookup_set_same.
Qed.

Lemma sail_postlude_dispatch_lookup_other r s :
  ST.register_beq r sail_written_event_index_reg = false ->
  ST.register_lookup r (sail_postlude_dispatch_state s) =
  ST.register_lookup r s.
Proof.
  intro H. unfold sail_postlude_dispatch_state.
  apply (register_lookup_set_other sail_written_event_index_reg r None s).
  exact H.
Qed.

(* The fragment cannot fabricate changes in architectural state that the
   following try_step postlude depends on: mip, misa, counters, PC, and
   privilege are all framed. *)
Lemma sail_postlude_dispatch_preserves_mip s :
  ST.register_lookup sail_mip_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_mip_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Lemma sail_postlude_dispatch_preserves_misa s :
  ST.register_lookup sail_misa_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_misa_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Lemma sail_postlude_dispatch_preserves_mcycle s :
  ST.register_lookup sail_mcycle_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_mcycle_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Lemma sail_postlude_dispatch_preserves_mtime s :
  ST.register_lookup sail_mtime_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_mtime_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Lemma sail_postlude_dispatch_preserves_pc s :
  ST.register_lookup sail_pc_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_pc_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Lemma sail_postlude_dispatch_preserves_priv s :
  ST.register_lookup sail_priv_reg (sail_postlude_dispatch_state s) =
  ST.register_lookup sail_priv_reg s.
Proof.
  apply sail_postlude_dispatch_lookup_other. reflexivity.
Qed.

Definition sail_account_with_dispatch retired : ST.M unit :=
  ST.Defs.bind (ClockBridge.sail_retire_counter retired) (fun _ =>
    ST.Defs.bind sail_postlude_dispatch (fun _ => Sail.tick_clock tt)).

Definition account_dispatch_state retired s :=
  ClockBridge.tick_clock_state
    (sail_postlude_dispatch_state (ClockBridge.retire_counter_state retired s)).

Lemma account_dispatch_state_lookup_other r retired s :
  ST.register_beq r ClockBridge.sail_mtime_reg = false ->
  ST.register_beq r ClockBridge.sail_mcycle_reg = false ->
  ST.register_beq r sail_written_event_index_reg = false ->
  ST.register_beq r ClockBridge.sail_minstret_reg = false ->
  ST.register_lookup r (account_dispatch_state retired s) = ST.register_lookup r s.
Proof.
  intros Ht Hc He Hi. unfold account_dispatch_state.
  now rewrite ClockBridge.tick_clock_lookup_other, sail_postlude_dispatch_lookup_other,
    ClockBridge.retire_counter_lookup_other.
Qed.

Lemma account_dispatch_preserves_pc retired s :
  PCBridge.sail_pc (account_dispatch_state retired s) = PCBridge.sail_pc s.
Proof.
  apply (account_dispatch_state_lookup_other PCBridge.sail_pc_reg); reflexivity.
Qed.

Lemma account_dispatch_preserves_xread retired s r :
  XRegBridge.sail_xread (account_dispatch_state retired s) r = XRegBridge.sail_xread s r.
Proof.
  unfold XRegBridge.sail_xread.
  destruct (XRegBridge.sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply XRegBridge.sail_xreg_ordinal_range in Hx.
  apply (account_dispatch_state_lookup_other (ST.R_bitvector_64 x)); try reflexivity.
  all: cbn [ClockBridge.sail_mtime_reg ClockBridge.sail_mcycle_reg
    ClockBridge.sail_minstret_reg ST.register_beq];
    apply Z.eqb_neq;
    lazymatch goal with
    | |- ?ord <> ?dst =>
      let n := eval vm_compute in dst in change (ord <> n); lia
    end.
Qed.

(* Respect the actual ordering: retire, dispatch/clear triggers, then
   the outer clock policy. RVFI, success assertions and hooks are separate. *)
Theorem sail_counter_dispatch_suffix_agrees fallback retired inc_cy inc_ir cs s :
  ClockBridge.R_counters cs s ->
  ClockBridge.clock_gate s (ST.register_lookup ClockBridge.sail_priv_reg s) = inc_cy ->
  (retired && ST.register_lookup ClockBridge.sail_minstret_increment_reg s)%bool = inc_ir ->
  ST.register_lookup sail_written_trigger_index_reg s = None ->
  exists tr,
    let s' := account_dispatch_state retired s in
    sail_run (with_registers fallback) (sail_account_with_dispatch retired) s tt s' tr /\
    ClockBridge.R_counters (bump_counters_with inc_cy inc_ir cs) s'.
Proof.
  intros [Hcy Hir] Hg Hret Hnone.
  set (s0 := ClockBridge.retire_counter_state retired s).
  set (s1 := sail_postlude_dispatch_state s0).
  assert (Hnone0 : ST.register_lookup sail_written_trigger_index_reg s0 = None).
  { unfold s0. rewrite ClockBridge.retire_counter_lookup_other by reflexivity. exact Hnone. }
  destruct (ClockBridge.sail_retire_counter_exact fallback retired s) as [tr0 H0].
  destruct (sail_postlude_dispatch_exact fallback s0 Hnone0) as [tr1 H1].
  destruct (ClockBridge.sail_tick_clock_exact fallback s1) as [tr2 H2].
  exists (tr0 ++ (tr1 ++ tr2))%list.
  cbv zeta. unfold account_dispatch_state. fold s0 s1. split.
  - unfold sail_account_with_dispatch.
    eapply sail_run_bind; [exact H0 |]. eapply sail_run_bind; eassumption.
  - unfold ClockBridge.R_counters, bump_counters_with. split; cbn [set_counters].
    + rewrite ClockBridge.tick_clock_mcycle. unfold s1.
      unfold ClockBridge.clock_gate.
      rewrite !sail_postlude_dispatch_lookup_other by reflexivity.
      fold (ClockBridge.clock_gate s0 (ST.register_lookup ClockBridge.sail_priv_reg s0)).
      unfold s0. rewrite ClockBridge.retire_counter_preserves_clock_gate, Hg.
      rewrite ClockBridge.retire_counter_lookup_other by reflexivity.
      now rewrite Hcy.
    + rewrite ClockBridge.tick_clock_preserves_minstret. unfold s1.
      rewrite sail_postlude_dispatch_lookup_other by reflexivity.
      unfold s0. now rewrite ClockBridge.retire_counter_minstret, Hret, Hir.
Qed.
