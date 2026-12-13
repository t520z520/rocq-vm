(** Exact Sail endpoint of a successful, aligned Bare base-ALU macro.
    Keeping this witness explicit lets frame proofs extend the projected
    PC/GPR/counter agreement without changing the existing step API. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro PCBridge XRegBridge ClockBridge RamReadAdapter DecodedBaseALU
  ActiveOpImm TryStepSuccess BareFetch FetchWordAgreement DecodeEquiv_OpImm.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Open Scope Z_scope.

Definition bare_alu_sample_state s :=
  sample_retirement_state (quiescent_irq_state s).

Definition bare_alu_sail_final h s c rd :=
  tick_clock_state (successful_try_step_state
    (active_base_alu_body_state h (bare_alu_sample_state s) c rd)).

Lemma bare_alu_sail_final_event h s c rd :
  ST.register_lookup SailPostlude.sail_written_event_index_reg
    (bare_alu_sail_final h s c rd) = None.
Proof.
  unfold bare_alu_sail_final, successful_try_step_state.
  rewrite tick_clock_lookup_other by reflexivity.
  apply SailPostlude.sail_postlude_dispatch_state_event_index.
Qed.

Local Lemma bare_alu_sample_lookup q s :
  ST.register_beq q sail_minstret_increment_reg = false ->
  ST.register_beq q SailIrqUpdate.r_mip = false ->
  ST.register_lookup q (bare_alu_sample_state s) = ST.register_lookup q s.
Proof.
  intros Hsample Hip. unfold bare_alu_sample_state, quiescent_irq_state.
  now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other.
Qed.

Local Lemma bare_alu_sample_profile s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (bare_alu_sample_state s) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor; rewrite ?bare_alu_sample_lookup by reflexivity; assumption.
Qed.

Local Lemma bare_alu_body_lookup q h s0 c rd :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_base_alu_body_state h s0 c rd) = ST.register_lookup q s0.
Proof.
  intros Hpc Hx. unfold active_base_alu_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  now apply register_lookup_set_other.
Qed.

Lemma bare_alu_sail_final_lookup_other q h s c rd :
  ST.register_beq q sail_mtime_reg = false ->
  ST.register_beq q sail_mcycle_reg = false ->
  ST.register_beq q SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq q sail_minstret_reg = false ->
  ST.register_beq q sail_pc_reg = false ->
  ST.register_beq q sail_nextpc_reg = false ->
  ST.register_beq q sail_minstret_increment_reg = false ->
  ST.register_beq q SailIrqUpdate.r_mip = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (bare_alu_sail_final h s c rd) = ST.register_lookup q s.
Proof.
  intros Htime Hcycle Hevent Hinst Hpc Hnext Hsample Hip Hx.
  unfold bare_alu_sail_final.
  change (ST.register_lookup q (SailPostlude.account_dispatch_state true
    (put_sail_pc (active_base_alu_body_state h (bare_alu_sample_state s) c rd)
      (sail_nextpc (active_base_alu_body_state h (bare_alu_sample_state s) c rd)))) =
    ST.register_lookup q s).
  rewrite SailPostlude.account_dispatch_state_lookup_other by assumption.
  unfold put_sail_pc.
  rewrite register_lookup_set_other, bare_alu_body_lookup by assumption.
  now apply bare_alu_sample_lookup.
Qed.

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects)) m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Theorem bare_alu_sail_final_runs base size h s ram step_no exit_wait c rd r :
  R_pc h s ->
  R_xregs h s ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_irqs_quiescent s ->
  let pc := hart_pc h in
  let word := ram_word32 ram pc in
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  bv_extract 0 2 word = Z_to_bv 2 3 ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  range_contains base size pc W4 = true ->
  sail_bare_fetch_profile s pc r ->
  exists tr,
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false (bare_alu_sail_final h s c rd) ram tr.
Proof.
  intros Hpc Hx Hactive Htrigger Help Hquiescent pc word Hdecode Hlow Halign Hrange Hprofile.
  pose proof (bare_alu_sample_profile s pc r Hprofile)
    as [Hpriv Hclint Hsig Hhtif Hpma Hexec Hpmp].
  destruct Hquiescent as [Hmip Hmie Hmsip Hsig_msip Hmtimer Hstce].
  set (s0 := bare_alu_sample_state s) in *.
  set (s_irq := quiescent_irq_state s).
  set (p := ST.register_lookup sail_priv_reg s0).
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig_msip Hmtimer Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hu'.
  assert (Hx0 : R_xregs h s0).
  { intro i. rewrite (Hx i). unfold s0, bare_alu_sample_state.
    rewrite sample_retirement_preserves_xread.
    unfold sail_xread. destruct (sail_xreg i) as [x|] eqn:Hi; [|reflexivity].
    apply sail_xreg_ordinal_range in Hi.
    unfold quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
    cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
    lazymatch goal with
    | |- ?ord <> ?dst =>
      let n := eval vm_compute in dst in change (ord <> n); lia
    end. }
  assert (Hpc0 : sail_pc s0 = pc).
  { unfold s0, sail_pc. rewrite bare_alu_sample_lookup by reflexivity. symmetry. exact Hpc. }
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0. now rewrite bare_alu_sample_lookup by reflexivity. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite bare_alu_sample_lookup by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p) as [te He].
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hf.
    rewrite Hpc0 in Hf. apply Hf; assumption. }
  destruct Hfetch as [tf Hf].
  destruct (sail_run_hart_active_base_alu base size h s0 ram step_no word c rd false
    ti te tf Hx0 Hi He Hf Hdecode Help0) as [ta Ha].
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { unfold s_irq, quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  set (sb := active_base_alu_body_state h s0 c rd) in *.
  assert (Hactive_b : ST.register_lookup SailPostlude.sail_hart_state_reg sb = ST.HART_ACTIVE tt).
  { unfold sb, s0. now rewrite bare_alu_body_lookup, bare_alu_sample_lookup by reflexivity. }
  assert (Htrigger_b : ST.register_lookup SailPostlude.sail_written_trigger_index_reg sb = None).
  { unfold sb, s0. now rewrite bare_alu_body_lookup, bare_alu_sample_lookup by reflexivity. }
  exact (sail_macro_success_from_active (with_plain_ram_reads base size reject_effects)
    step_no exit_wait s ram s_irq ram sb ram
    (active_base_alu_instruction_info s0 word c rd false) tu ta
    (strict_run_under_registers base size _ _ _ _ _ _ Hu') Hactive_irq
    (strict_run_under_registers base size _ _ _ _ _ _ Ha) Hactive_b Htrigger_b).
Qed.

Lemma bare_alu_sail_final_unique base size h s ram step_no exit_wait c rd s' tr tr' :
  sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    step_no exit_wait (fun _ => true) s ram false (bare_alu_sail_final h s c rd) ram tr ->
  sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    step_no exit_wait (fun _ => true) s ram false s' ram tr' ->
  s' = bare_alu_sail_final h s c rd.
Proof.
  intros Hcanonical Hrun. unfold sail_macro_step in Hcanonical, Hrun.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (_ & Hstate & _).
  now injection Hstate.
Qed.

Corollary bare_opimm_sail_final_runs base size h s ram step_no exit_wait op imm rs rd r :
  R_pc h s ->
  R_xregs h s ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_irqs_quiescent s ->
  let pc := hart_pc h in
  ram_word32 ram pc = encode_opimm op imm rs rd ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  range_contains base size pc W4 = true ->
  sail_bare_fetch_profile s pc r ->
  exists tr,
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false
      (bare_alu_sail_final h s (BaseImm op imm rs) rd) ram tr.
Proof.
  intros Hpc Hx Hactive Htrigger Help Hquiescent pc Hword Halign Hrange Hprofile.
  apply (bare_alu_sail_final_runs base size h s ram step_no exit_wait
    (BaseImm op imm rs) rd r Hpc Hx Hactive Htrigger Help Hquiescent).
  - unfold pc in Hword. rewrite Hword. apply sail_decode_opimm.
  - unfold pc in Hword. rewrite Hword. apply encode_opimm_low_two.
  - exact Halign.
  - exact Hrange.
  - exact Hprofile.
Qed.
