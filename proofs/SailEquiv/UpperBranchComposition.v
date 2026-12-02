From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm RamReadAdapter ClockBridge SeqMacro SailMacro TryStepSuccess
  BareFetch OpImmComposition SailEarlyReturn FetchWordAgreement Bitfield StoreBuffer
  ExecEquiv_Upper DecodeEquiv_Upper ExecEquiv_Branch DecodeEquiv_Branch ActiveOpImm.
From RocqVM.ISA Require Import PMP Sv39.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Shared local helpers (copies of the [Local] lemmas in ActiveOpImm). *)
(* ------------------------------------------------------------------ *)

Local Lemma pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma memory_trigger_disabled p payload gva :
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

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects)) m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Local Lemma registered_ram_reads_run_sound base size A (m : ST.M A) st v st' tr :
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects)) m st v st' tr ->
  bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd st) (snd st').
Proof.
  intro Hrun.
  assert (Hstrict : sail_run (registers_and_ram_reads base size) m st v st' tr).
  { apply (sail_run_embed (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (registers_and_ram_reads base size) (fun x => x)); [|exact Hrun].
    intros U oc [s ram] a p H. destruct oc; exact H. }
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hstrict)).
Qed.

(* ------------------------------------------------------------------ *)
(* Upper immediate (LUI / AUIPC) active body.                          *)
(* ------------------------------------------------------------------ *)

Definition active_upper_body_state h s (imm : bv 20) (rd : reg_id) (op : ST.uop) : ST.regstate :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)) rd (upper_result h imm op).

Definition upper_instruction_info_ins s word (ins : ST.instruction) reentrant : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 word;
     ST.instr_info_compressed := false |}.

Definition active_upper_instruction_info s word (imm : bv 20) (rd : reg_id) (op : ST.uop)
    reentrant : ST.instr_info :=
  upper_instruction_info_ins s word (ST.UTYPE (imm, ST.Regidx rd, op)) reentrant.

(* Exact-state version of [execute_upper_agrees], keeping the computed
   witness state available for the macro composition below. *)
Lemma execute_upper_exact fallback h s (imm : bv 20) (rd : reg_id) (op : ST.uop) :
  R_pc h s ->
  R_xregs h s ->
  exists tr,
    sail_run (with_registers fallback) (Sail.execute_UTYPE imm (ST.Regidx rd) op)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd (upper_result h imm op)) tr.
Proof.
  intros Hpc HR.
  set (v := upper_result h imm op).
  destruct (sail_wX_bits_runs fallback s rd v) as [tw Hw].
  destruct op.
  - exists (tw ++ []).
    unfold Sail.execute_UTYPE.
    eapply (sail_run_bind _ (Sail.wX_bits (ST.Regidx rd) v)); [exact Hw | constructor].
  - destruct (sail_get_arch_pc_runs fallback s) as [tr Hr].
    exists ((tr ++ []) ++ (tw ++ [])).
    unfold Sail.execute_UTYPE.
    eapply sail_run_bind with (v := v) (s1 := s).
    + eapply sail_run_bind; [exact Hr |].
      unfold v, upper_result, R_pc in *. rewrite Hpc. constructor.
    + eapply sail_run_bind; [exact Hw | constructor].
Qed.

(* The actual [run_hart_active] execution, abstracted over the decoded
   instruction so that the large script does not unfold the instruction's
   own semantics. *)
Lemma sail_run_hart_active_ins base size s ram step_no word
    (ins : ST.instruction) s_body reentrant t_irq t_reenter t_fetch tex :
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  Sail.ext_decode word = ST.returnM ins ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_run (registers_and_ram_reads base size) (Sail.execute ins)
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4), ram)
    Sail.RETIRE_SUCCESS (s_body, ram) tex ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, upper_instruction_info_ins s word ins reentrant))
    (s_body, ram) tr.
Proof.
  intros Hirq Hreenter Hfetch Hdecode Help Hexec.
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rewrite Hdecode, mr_lift_return, mr_bind_return.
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

Theorem sail_run_hart_active_upper base size h s ram step_no word
    (imm : bv 20) (rd : reg_id) (op : ST.uop) reentrant
    t_irq t_reenter t_fetch :
  R_pc h s ->
  R_xregs h s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  Sail.ext_decode word = ST.returnM (ST.UTYPE (imm, ST.Regidx rd, op)) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_upper_instruction_info s word imm rd op reentrant))
    (active_upper_body_state h s imm rd op, ram) tr.
Proof.
  intros Hpc Hx Hirq Hreenter Hfetch Hdecode Help.
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hpc_pc : R_pc h s_pc).
  { unfold R_pc in *. unfold s_pc. rewrite sail_pc_put_nextpc. exact Hpc. }
  assert (Hx_pc : R_xregs h s_pc).
  { intro r. unfold s_pc. rewrite nextpc_write_preserves_xread. apply Hx. }
  destruct (execute_upper_exact reject_effects h s_pc imm rd op Hpc_pc Hx_pc)
    as (tex & Hex0).
  assert (Hex : sail_run (with_registers reject_effects)
    (Sail.execute (ST.UTYPE (imm, ST.Regidx rd, op))) s_pc
    Sail.RETIRE_SUCCESS (sail_xwrite s_pc rd (upper_result h imm op)) tex).
  { change (sail_run (with_registers reject_effects)
      (Sail.execute_UTYPE imm (ST.Regidx rd) op) s_pc
      Sail.RETIRE_SUCCESS (sail_xwrite s_pc rd (upper_result h imm op)) tex).
    exact Hex0. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hex) as Hexec.
  destruct (sail_run_hart_active_ins base size s ram step_no word
    (ST.UTYPE (imm, ST.Regidx rd, op)) (sail_xwrite s_pc rd (upper_result h imm op))
    reentrant t_irq t_reenter t_fetch tex
    Hirq Hreenter Hfetch Hdecode Help Hexec) as [tr Hrun].
  exists tr. unfold active_upper_instruction_info, active_upper_body_state.
  fold s_pc. exact Hrun.
Qed.

Local Lemma active_upper_body_lookup q h s (imm : bv 20) (rd : reg_id) (op : ST.uop) :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_upper_body_state h s imm rd op) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_upper_body_state, put_sail_nextpc.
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

Definition retire_upper h (imm : bv 20) (rd : reg_id) (op : ST.uop)
    tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (upper_result h imm op))
    (bv_add_Z (hart_pc h) len).

Lemma hart_upper_step `{FloatOps} cfg irqs mtime h (imm : bv 20) (rd : reg_id)
    (op : ST.uop) txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_upper op rd (upper_imm imm))) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_upper h imm rd op tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_upper.
  destruct op; cbn [vm_upper upper_result].
  - eapply Step_UpperImm with (imm := upper_imm imm) (is_auipc := false); eauto.
  - eapply Step_UpperImm with (imm := upper_imm imm) (is_auipc := true); eauto.
Qed.

(* The Sail suffix starts at an already decoded instruction, after the
   fetch code has installed nextPC. *)
Definition upper_pc_state h s (imm : bv 20) (rd : reg_id) (op : ST.uop) :=
  let s1 := sail_xwrite s rd (upper_result h imm op) in
  put_sail_pc s1 (sail_nextpc s1).

Theorem decoded_upper_hart_and_sail_exact `{FloatOps} cfg irqs mtime fallback h s
    (imm : bv 20) (rd : reg_id) (op : ST.uop) txns len raw tlb ic base size ram :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (vm_upper op rd (upper_imm imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_upper h imm rd op tlb ic len in
  let s' := upper_pc_state h s imm rd op in
  exists tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.execute_UTYPE imm (ST.Regidx rd) op) (fun _ => Sail.tick_pc tt))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros Hpc HR Hnext Hempty Hw Hi Hfetch Hbus h' s'.
  pose proof (hart_upper_step cfg irqs mtime h imm rd op txns len raw tlb ic Hw Hi Hfetch)
    as Hstep.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_upper, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  destruct (execute_upper_exact fallback h s imm rd op Hpc HR) as [tr Hrun].
  set (s1 := sail_xwrite s rd (upper_result h imm op)) in *.
  assert (Hx : R_xregs (write_xreg h rd (upper_result h imm op)) s1).
  { now apply R_xregs_write. }
  assert (Hfall : sail_nextpc s1 = bv_add_Z (hart_pc h) len).
  { unfold s1. now rewrite xwrite_preserves_sail_nextpc. }
  destruct (sail_tick_pc_runs fallback s1) as [tr2 Htick].
  unfold s', upper_pc_state. fold s1.
  exists (tr ++ tr2). split; [exact Hmacro |].
  split; [eapply sail_run_bind; eassumption |].
  split.
  - unfold R_pc. rewrite sail_pc_put_pc, Hfall. reflexivity.
  - intro r. rewrite pc_write_preserves_xread, <- (Hx r).
    unfold h', retire_upper, read_xreg, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

(* A real Sail macro and a real handwritten macro, with both fetch runs and
   the Sail interrupt-related runs supplied. *)
Theorem upper_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word (imm : bv 20) (rd : reg_id) (op : ST.uop)
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch :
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
  fetch_instr cfg h txns (FetchOk 4 word (Some (vm_upper op rd (upper_imm imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word = ST.returnM (ST.UTYPE (imm, ST.Regidx rd, op)) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_upper h imm rd op tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hw Hint Hf Hb Hdecode Hupdate
    s0 p Hdispatch Hreenter Hfetch h'.
  assert (Hpc0 : R_pc h s0).
  { unfold R_pc in *. unfold s0, sail_pc. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hpc. }
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_run_hart_active_upper base size h s0 ram step_no word imm rd op reentrant
    t_irq t_reenter t_fetch Hpc0 Hx0 Hdispatch Hreenter Hfetch Hdecode Help0) as [ta Hbody].
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  set (s_body := active_upper_body_state h s0 imm rd op) in *.
  assert (Hpc_pre : R_pc h s_pre).
  { unfold R_pc in *. unfold s_pre. rewrite sail_pc_put_nextpc. exact Hpc0. }
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc0. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq).
    { unfold s0, sail_pc. apply (sample_retirement_lookup_other sail_pc_reg). reflexivity. }
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) = bv_add_Z (hart_pc h) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  destruct (decoded_upper_hart_and_sail_exact cfg irqs mtime reject_effects h s_pre
    imm rd op txns 4 word tlb ic base size ram
    Hpc_pre Hx_pre Hnext Hempty Hw Hint Hf Hb) as (unused & Hmacro & _).
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_upper_body_state. fold s_pre.
    rewrite xwrite_preserves_sail_nextpc, Hnext. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { pose proof (R_xregs_write h s_pre rd (upper_result h imm op) Hx_pre) as Hr.
    intro r. unfold s_body, active_upper_body_state.
    fold s_pre. rewrite <- (Hr r).
    unfold h', retire_upper, read_xreg, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_upper_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_upper_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_upper_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_upper_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_upper_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_upper, retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_upper_instruction_info s0 word imm rd op reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_upper_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

(* ------------------------------------------------------------------ *)
(* Discharging the quiescent fetch profile for LUI / AUIPC.            *)
(* ------------------------------------------------------------------ *)

Lemma encode_upper_low_two op (imm : bv 20) (rd : reg_id) :
  bv_extract 0 2 (encode_upper op imm rd) = Z_to_bv 2 3.
Proof.
  unfold encode_upper.
  rewrite (extract_concat_low 20%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply bv_eq. destruct op; reflexivity.
Qed.

Local Lemma quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma quiescent_irq_preserves_opimm_state h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma bare_fetch_profile_setup s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

Local Lemma aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma not_compressed_low2 ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

(* Discharge the control and interrupt computations for this successful
   profile. The only remaining Sail run supplied is the framed base fetch. *)
Theorem upper_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 20) (rd : reg_id) (op : ST.uop) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (vm_upper op rd (upper_imm imm)) ->
  Sail.ext_decode word = ST.returnM (ST.UTYPE (imm, ST.Regidx rd, op)) ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  exists ic s' tr,
    let h' := retire_upper h imm rd op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hrel [Hmip Hmie Hmsip Hsig Htm Hstce] Hempty Hwait Hint pc hi word Hnon Hvm Hdecoded
    Halign Hbare Hplo Hphi Hb0 Hb1 [tf Hfetch].
  set (s_irq := quiescent_irq_state s).
  assert (Hx_irq : R_opimm_initial h s_irq) by (now apply quiescent_irq_preserves_opimm_state).
  destruct Hx_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hu'.
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnon Hbare Hplo Hphi Hb0 Hb1)
    as (ic & Hf & Hb).
  unfold word, pc in Hvm. rewrite Hvm in Hf.
  destruct (upper_macro_from_matching_fetch cfg irqs mtime h s s_irq base size ram step_no exit_wait
    word imm rd op (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Hu' Hi He Hfetch) as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

(* Encoded-word version: the RAM contains exactly [encode_upper]. *)
Corollary upper_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 20) (rd : reg_id) (op : ST.uop) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_upper op imm rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_upper h imm rd op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (bare_fetch_profile_setup s pc r Hprof) as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. unfold pc in *. rewrite Hword.
    apply encode_upper_low_two. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  eapply (upper_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait imm rd op
    Hinit Hirq Hempty Hw Hint).
  - exact Hnc.
  - unfold pc in *. rewrite Hword. apply vm_decode_upper.
  - unfold pc in *. rewrite Hword. apply sail_decode_upper.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr2.
  - exact Hhi.
  - exact Hfetch.
Qed.

(* ------------------------------------------------------------------ *)
(* Conditional branches (BEQ/BNE/BLT/BGE/BLTU/BGEU).                   *)
(* ------------------------------------------------------------------ *)

Local Lemma put_sail_nextpc_idem s v w :
  put_sail_nextpc (put_sail_nextpc s v) w = put_sail_nextpc s w.
Proof.
  unfold put_sail_nextpc, ST.register_set, sail_nextpc_reg.
  cbn.
  destruct s. cbn.
  f_equal.
  apply functional_extensionality. intro r'.
  destruct (ST.register_bitvector_64_beq r' ST.nextPC) eqn:H; reflexivity.
Qed.

Definition branch_taken h (op : ST.bop) (rs1 rs2 : reg_id) : bool :=
  eval_branch (vm_bop op) (read_xreg h rs1) (read_xreg h rs2).

Definition branch_target h (imm : bv 13) : word64 :=
  bv_add (hart_pc h) (sext64 imm).

Definition active_branch_body_state h s (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop) :
    ST.regstate :=
  put_sail_nextpc s
    (if branch_taken h op rs1 rs2 then branch_target h imm
     else @add_vec_int 64 (sail_pc s) 4).

Local Lemma branch_shape imm (rs1 rs2 : reg_id) op :
  Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op =
    ST.Defs.bind
      (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
          ST.returnM (sail_branch_test op x y))))
      (fun taken =>
        if taken then
          ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
            Sail.jump_to (bv_add pc (sext64 imm)))
        else ST.returnM Sail.RETIRE_SUCCESS).
Proof. destruct op; reflexivity. Qed.

Lemma execute_branch_exact fallback h s (imm : bv 13) (rs1 rs2 : reg_id) op len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let taken := branch_taken h op rs1 rs2 in
  let target := branch_target h imm in
  (taken = true -> aligned_jump target) ->
  exists tr,
    sail_run (with_registers fallback) (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
      s Sail.RETIRE_SUCCESS
      (if taken then put_sail_nextpc s target else s) tr.
Proof.
  intros Hpc HR Hfall taken target Htarget.
  rewrite branch_shape.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  assert (Hv : sail_branch_test op (sail_xread s rs1) (sail_xread s rs2) = taken).
  { unfold taken, branch_taken. rewrite branch_test_agrees, <- !HR. reflexivity. }
  assert (Htest : sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y => ST.returnM (sail_branch_test op x y))))
    s taken s (tr1 ++ (tr2 ++ []))).
  { eapply sail_run_bind; [exact Hr1 |].
    eapply sail_run_bind; [exact Hr2 |].
    rewrite <- Hv. constructor. }
  destruct taken eqn:Ht.
  - destruct (sail_get_arch_pc_runs fallback s) as [tpc Hread].
    destruct (sail_aligned_jump_runs fallback s target (Htarget eq_refl)) as [tj Hjump].
    exists ((tr1 ++ (tr2 ++ [])) ++ (tpc ++ tj)).
    eapply sail_run_bind; [exact Htest |].
    eapply sail_run_bind; [exact Hread |].
    unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump.
  - exists ((tr1 ++ (tr2 ++ [])) ++ []).
    eapply sail_run_bind; [exact Htest | constructor].
Qed.

Local Lemma active_branch_body_lookup q h s (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop) :
  ST.register_beq q sail_nextpc_reg = false ->
  ST.register_lookup q (active_branch_body_state h s imm rs1 rs2 op) =
    ST.register_lookup q s.
Proof.
  intros Hpc. unfold active_branch_body_state, put_sail_nextpc.
  now apply register_lookup_set_other.
Qed.

Theorem sail_run_hart_active_branch base size h s ram step_no word
    (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop) reentrant
    t_irq t_reenter t_fetch :
  R_pc h s ->
  R_xregs h s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  Sail.ext_decode word =
    ST.returnM (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  (branch_taken h op rs1 rs2 = true -> aligned_jump (branch_target h imm)) ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute
       (ST.Retire_Success tt,
        upper_instruction_info_ins s word
          (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) reentrant))
    (active_branch_body_state h s imm rs1 rs2 op, ram) tr.
Proof.
  intros Hpc Hx Hirq Hreenter Hfetch Hdecode Help Htarget.
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hpc_pc : R_pc h s_pc).
  { unfold R_pc in *. unfold s_pc. rewrite sail_pc_put_nextpc. exact Hpc. }
  assert (Hx_pc : R_xregs h s_pc).
  { intro r. unfold s_pc. rewrite nextpc_write_preserves_xread. apply Hx. }
  assert (Hnext : sail_nextpc s_pc = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc. unfold s_pc. rewrite sail_nextpc_put_nextpc.
    rewrite Hpc.
    change (bv_add (sail_pc s) (Z_to_bv 64 4) = bv_add_Z (sail_pc s) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  destruct (execute_branch_exact reject_effects h s_pc imm rs1 rs2 op 4 Hpc_pc Hx_pc Hnext
    Htarget) as [tex Hex0].
  assert (Hend : (if branch_taken h op rs1 rs2
      then put_sail_nextpc s_pc (branch_target h imm) else s_pc) =
    active_branch_body_state h s imm rs1 rs2 op).
  { unfold active_branch_body_state, s_pc.
    destruct (branch_taken h op rs1 rs2) eqn:Ht; cbn [put_sail_nextpc].
    - apply put_sail_nextpc_idem.
    - reflexivity. }
  rewrite Hend in Hex0.
  assert (Hex : sail_run (with_registers reject_effects)
    (Sail.execute (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)))
    s_pc Sail.RETIRE_SUCCESS (active_branch_body_state h s imm rs1 rs2 op) tex).
  { change (sail_run (with_registers reject_effects)
      (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
      s_pc Sail.RETIRE_SUCCESS (active_branch_body_state h s imm rs1 rs2 op) tex).
    exact Hex0. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hex) as Hexec.
  destruct (sail_run_hart_active_ins base size s ram step_no word
    (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op))
    (active_branch_body_state h s imm rs1 rs2 op) reentrant t_irq t_reenter t_fetch tex
    Hirq Hreenter Hfetch Hdecode Help Hexec) as [tr Hrun].
  exists tr. exact Hrun.
Qed.

Definition retire_branch h (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop)
    tlb ic len :=
  let taken := branch_taken h op rs1 rs2 in
  let next_pc := if taken then branch_target h imm else bv_add_Z (hart_pc h) len in
  retire_to (set_icache (set_tlb h tlb) ic) next_pc.

Lemma hart_branch_step `{FloatOps} cfg irqs mtime h (imm : bv 13) (rs1 rs2 : reg_id)
    (op : ST.bop) txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk len raw (Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm))) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_branch h imm rs1 rs2 op tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_branch, branch_taken, branch_target.
  eapply Step_Branch with (op := vm_bop op) (rs1 := rs1) (rs2 := rs2)
    (imm := sext64 imm); [exact Hw | exact Hi | exact Hfetch].
Qed.

Theorem branch_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop)
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch :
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
  fetch_instr cfg h txns
    (FetchOk 4 word (Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word =
    ST.returnM (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) ->
  (branch_taken h op rs1 rs2 = true -> aligned_jump (branch_target h imm)) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_branch h imm rs1 rs2 op tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hw Hint Hf Hb Hdecode Htarget
    Hupdate s0 p Hdispatch Hreenter Hfetch h'.
  assert (Hpc0 : R_pc h s0).
  { unfold R_pc in *. unfold s0, sail_pc. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hpc. }
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_run_hart_active_branch base size h s0 ram step_no word imm rs1 rs2 op reentrant
    t_irq t_reenter t_fetch Hpc0 Hx0 Hdispatch Hreenter Hfetch Hdecode Help0 Htarget) as [ta Hbody].
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  set (s_body := active_branch_body_state h s0 imm rs1 rs2 op) in *.
  assert (Hpc_pre : R_pc h s_pre).
  { unfold R_pc in *. unfold s_pre. rewrite sail_pc_put_nextpc. exact Hpc0. }
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_branch, retire_to, set_csr, set_pc, set_tlb, set_icache. exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { pose proof (hart_branch_step cfg irqs mtime h imm rs1 rs2 op txns 4 word tlb ic
      Hw Hint Hf) as Hstep.
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_branch_body_state, h', retire_branch.
    rewrite sail_nextpc_put_nextpc.
    destruct (branch_taken h op rs1 rs2) eqn:Ht; cbn [branch_target].
    - reflexivity.
    - unfold R_pc in Hpc0. rewrite Hpc0.
      change (bv_add (sail_pc s0) (Z_to_bv 64 4) = bv_add_Z (sail_pc s0) 4).
      apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { intro r. unfold s_body, active_branch_body_state, h', retire_branch, retire_to, set_csr,
      set_pc, set_tlb, set_icache, read_xreg. cbn.
    rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_branch_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_branch_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_branch_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_branch_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_branch_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_branch, retire_to. destruct (branch_taken h op rs1 rs2); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body
    (upper_instruction_info_ins s0 word
      (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_branch_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

Lemma encode_branch_low_two op (imm12 : bv 12) (rs1 rs2 : reg_id) :
  bv_extract 0 2 (encode_branch op imm12 rs1 rs2) = Z_to_bv 2 3.
Proof.
  unfold encode_branch.
  rewrite (extract_concat_low 1%N 31%N) by lia.
  rewrite (extract_concat_low 6%N 25%N) by lia.
  rewrite (extract_concat_low 5%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 4%N 8%N) by lia.
  rewrite (extract_concat_low 1%N 7%N) by lia.
  apply bv_eq. reflexivity.
Qed.

(* Discharge the control and interrupt computations for a branch profile. *)
Theorem branch_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 13) (rs1 rs2 : reg_id) (op : ST.bop) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (I_Branch (vm_bop op) rs1 rs2 (sext64 imm)) ->
  Sail.ext_decode word = ST.returnM (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  (branch_taken h op rs1 rs2 = true -> aligned_jump (branch_target h imm)) ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  exists ic s' tr,
    let h' := retire_branch h imm rs1 rs2 op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hrel [Hmip Hmie Hmsip Hsig Htm Hstce] Hempty Hwait Hint pc hi word Hnon Hvm Hdecoded
    Halign Hbare Hplo Hphi Hb0 Hb1 Htarget [tf Hfetch].
  set (s_irq := quiescent_irq_state s).
  assert (Hx_irq : R_opimm_initial h s_irq) by (now apply quiescent_irq_preserves_opimm_state).
  destruct Hx_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hu'.
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnon Hbare Hplo Hphi Hb0 Hb1)
    as (ic & Hf & Hb).
  unfold word, pc in Hvm. rewrite Hvm in Hf.
  destruct (branch_macro_from_matching_fetch cfg irqs mtime h s s_irq base size ram step_no exit_wait
    word imm rs1 rs2 op (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Htarget Hu' Hi He Hfetch) as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

(* Encoded-word version: the RAM contains exactly [encode_branch]. *)
Corollary branch_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm12 : bv 12) (rs1 rs2 : reg_id) (op : ST.bop) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_branch op imm12 rs1 rs2 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  (branch_taken h op rs1 rs2 = true ->
    aligned_jump (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0)))) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_branch h (bv_concat 13 imm12 (Z_to_bv 1 0)) rs1 rs2 op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hhi
    Htarget Hprof.
  pose proof (bare_fetch_profile_setup s pc r Hprof) as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. unfold pc in *. rewrite Hword.
    apply encode_branch_low_two. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  eapply (branch_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait
    (bv_concat 13 imm12 (Z_to_bv 1 0)) rs1 rs2 op
    Hinit Hirq Hempty Hw Hint).
  - exact Hnc.
  - unfold pc in *. rewrite Hword. apply vm_decode_branch.
  - unfold pc in *. rewrite Hword. apply sail_decode_branch.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr2.
  - exact Hhi.
  - exact Htarget.
  - exact Hfetch.
Qed.
