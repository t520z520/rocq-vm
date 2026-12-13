From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  RamReadAdapter ClockBridge CounterCsrWrite SeqMacro SailMacro
  TryStepSuccess BareFetch SailEarlyReturn CsrExecCore FetchWitness
  MulEquiv_Op MulEquiv_Macro MulEquiv_Decode.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Local Lemma registered_ram_reads_run_sound base size A (m : ST.M A) st v st' tr :
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr ->
  bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd st) (snd st').
Proof.
  intro Hrun.
  assert (Hstrict : sail_run (registers_and_ram_reads base size) m st v st' tr).
  { apply (sail_run_embed (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (registers_and_ram_reads base size) (fun x => x)); [|exact Hrun].
    intros U oc [s ram] a p H. destruct oc; exact H. }
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hstrict)).
Qed.

Definition active_mul_body_state h s c rd :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)) rd
    (mul_value c h).

Definition active_mul_instruction_info s word c rd reentrant : ST.instr_info :=
  let ins := sail_mul c rd in
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 word;
     ST.instr_info_compressed := false |}.

Local Lemma active_mul_body_lookup q h s c rd :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_mul_body_state h s c rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_mul_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  now apply register_lookup_set_other.
Qed.

Local Ltac solve_active_frame :=
  first [reflexivity |
    let x := fresh "x" in let Hord := fresh "Hord" in
    intros x Hord; apply sail_xreg_ordinal_range in Hord;
    cbn [sail_mtime_reg sail_mcycle_reg sail_minstret_reg sail_minstret_increment_reg
         sail_mcountinhibit_reg sail_priv_reg ST.register_beq];
    first [reflexivity |
      apply Z.eqb_neq;
      lazymatch goal with
      | |- ?dst <> ?ord =>
        let n := eval vm_compute in dst in change (n <> ord); lia
      end]].

Local Lemma pending_trigger_disabled_mul p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma memory_trigger_disabled_mul p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac active_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* Actual active skeleton, but decoding is a real state-preserving Sail run.
   The decode run is composed before the landing-pad check, exactly as in
   the generated [run_hart_active] body. *)
Theorem sail_run_hart_active_from_decode_run base size s ram step_no word ins reentrant
    t_irq t_reenter t_fetch t_decode s_body t_exec :
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup SailPostlude.sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup SailPostlude.sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
    (s, ram) ins (s, ram) t_decode ->
  sail_run (registers_and_ram_reads base size) (Sail.execute ins)
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4), ram)
    Sail.RETIRE_SUCCESS (s_body, ram) t_exec ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_csr_instruction_info s word ins reentrant))
    (s_body, ram) tr.
Proof.
  intros Hirq Hreenter Hfetch Help Hdecode Hexec.
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled_mul, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite memory_trigger_disabled_mul, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite memory_trigger_disabled_mul, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_step Hdecode.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hlp |].
  cbn beta iota zeta. rewrite mr_bind_returnm.
  active_reg.
  eapply run_lift_then_catch2; [intros; reflexivity | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  active_step Hexec. constructor.
Qed.

(* Actual [run_hart_active] path for decoded MUL, with decoding supplied as
   a real state-preserving Sail run.  This avoids treating the misa.M/Zmmul
   dependent decoder result as a pure equality. *)
Theorem sail_run_hart_active_mul base size h s ram step_no word c rd reentrant
    t_irq t_reenter t_fetch t_decode :
  R_xregs h s ->
  mul_decoded_ok c ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
    (s, ram) (sail_mul c rd) (s, ram) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_mul_instruction_info s word c rd reentrant))
    (active_mul_body_state h s c rd, ram) tr.
Proof.
  intros Hx Hok Hirq Hreenter Hfetch Hdecode Help.
  set (s_pre := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx. }
  destruct (execute_mul_body reject_effects c h s_pre rd Hx_pre Hok)
    as [tex Hexec].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hexec)
    as Hexec'.
  destruct (sail_run_hart_active_from_decode_run base size s ram step_no word
    (sail_mul c rd) reentrant t_irq t_reenter t_fetch t_decode
    (active_mul_body_state h s c rd) tex
    Hirq Hreenter Hfetch Help Hdecode Hexec') as [tr Hrun].
  now exists tr.
Qed.

(* The matching-fetch macro for the decoded MUL family. It uses the real
   [run_hart_active]/[try_step] Sail path and the handwritten retirement
   step, with the Sail decode supplied as an actual run at the post-fetch
   state s0 (before the landing-pad check). *)
Theorem mul_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word c rd txns tlb ic reentrant
    t_update t_irq t_reenter t_fetch t_decode :
  R_pc h s_irq ->
  R_xregs h s_irq ->
  R_counters (hart_csr h) s_irq ->
  R_counter_inhibit (hart_csr h) s_irq ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk 4 word (Some (vm_mul_instr c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  mul_decoded_ok c ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
    (s0, ram) (sail_mul c rd) (s0, ram) t_decode ->
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_mul h c rd tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hw Hint Hf Hb Hok
    Hupdate s0 p Hdecode Hdispatch Hreenter Hfetch h'.
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq).
    { unfold s0, sail_pc. apply (sample_retirement_lookup_other sail_pc_reg). reflexivity. }
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) = bv_add_Z (hart_pc h) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  destruct (decoded_mul_hart_and_sail_exact cfg irqs mtime reject_effects h s_pre
    c rd txns 4 word tlb ic base size ram
    Hx_pre Hnext Hempty Hw Hint Hf Hok Hb) as (unused & Hmacro & _).
  set (s_body := active_mul_body_state h s0 c rd) in *.
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_mul_body_state. fold s_pre.
    rewrite xwrite_preserves_sail_nextpc, Hnext. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { pose proof (R_xregs_write h s_pre rd (mul_value c h) Hx_pre) as Hr.
    intro r. unfold s_body, active_mul_body_state.
    fold s_pre. rewrite <- (Hr r).
    unfold h', retire_mul, read_xreg, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_mul_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_mul_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_mul_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_mul_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_mul_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_mul, retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_run_hart_active_mul base size h s0 ram step_no word c rd reentrant
    t_irq t_reenter t_fetch t_decode Hx0 Hok Hdispatch Hreenter Hfetch Hdecode Help0)
    as [ta Hbody].
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_mul_instruction_info s0 word c rd reentrant)
    t_update ta (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody)
    Hactive_body Hnone_body Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr)
    as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_mul_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete decode certificate: a real MUL word in a state with misa.M  *)
(* enabled decodes to ST.MUL by a fuel-bounded run.                    *)
(* ------------------------------------------------------------------ *)

Definition mul_decode_fixture_op : ST.mul_op :=
  {| ST.mul_op_result_part := ST.Low;
     ST.mul_op_signed_rs1 := ST.Signed;
     ST.mul_op_signed_rs2 := ST.Signed |}.

Definition mul_decode_fixture_word : word32 :=
  encode_mul mul_decode_fixture_op (Z_to_bv 5 1) (Z_to_bv 5 2) (Z_to_bv 5 3).

Definition mul_decode_fixture_expected : ST.instruction :=
  ST.MUL (ST.Regidx (Z_to_bv 5 2), ST.Regidx (Z_to_bv 5 1),
          ST.Regidx (Z_to_bv 5 3), mul_decode_fixture_op).

Definition observe_mul_decode (r : ST.instruction)
    (_ : ST.regstate * RamState) tr : option (ST.instruction * bool) :=
  Some (r, forallb sail_event_not_register_write tr).

Example mul_decode_fixture_observe :
  observe_run observe_mul_decode
    (run_sail 1024 (registers_and_ram_reads 0 0)
      (Sail.ext_decode mul_decode_fixture_word) (fetch_state, empty_ram))
  = Some (mul_decode_fixture_expected, true).
Proof. vm_compute. reflexivity. Qed.

Lemma mul_decode_fixture_run :
  exists tr,
    sail_run (registers_and_ram_reads 0 0) (Sail.ext_decode mul_decode_fixture_word)
      (fetch_state, empty_ram) mul_decode_fixture_expected
      (fetch_state, empty_ram) tr.
Proof.
  pose proof mul_decode_fixture_observe as Ho.
  apply observe_run_success in Ho as (res & sr' & tr & Heval & Hobs).
  injection Hobs as Hins Hflag.
  subst res.
  pose proof (run_sail_sound _ _ _ _ _ _ _ Heval) as Hrun.
  pose proof (register_ram_read_trace_preserves_state 0 0 _ _ _ _ _ _ Hrun Hflag)
    as Hstate.
  subst sr'. exists tr. exact Hrun.
Qed.
