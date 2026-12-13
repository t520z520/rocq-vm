From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm RamReadAdapter ClockBridge SeqMacro SailMacro TryStepSuccess
  BareFetch OpImmComposition SailEarlyReturn FetchWordAgreement Bitfield.
From RocqVM.ISA Require Import PMP Sv39.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Open Scope Z_scope.

Record R_opimm_initial (h : HartState) (s : ST.regstate) : Prop := {
  opimm_initial_pc_rel : R_pc h s;
  opimm_initial_xregs_rel : R_xregs h s;
  opimm_initial_counters_rel : R_counters (hart_csr h) s;
  opimm_initial_inhibit_rel : R_counter_inhibit (hart_csr h) s;
  opimm_initial_cy_unfiltered :
    Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0");
  opimm_initial_ir_unfiltered :
    Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0");
  opimm_initial_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt;
  opimm_initial_no_trigger :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None;
  opimm_initial_no_landing_pad : ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0")
}.

Record sail_irqs_quiescent (s : ST.regstate) : Prop := {
  opimm_no_mip : ST.register_lookup SailIrqUpdate.r_mip s = SailIrqUpdate.sail_zero64;
  opimm_no_mie : ST.register_lookup SailIrqUpdate.r_mie s = SailIrqUpdate.sail_zero64;
  opimm_no_msip : access_vec_dec (ST.register_lookup SailIrqUpdate.r_msip s) 0 = ('b"0");
  opimm_no_sig_msip : ST.register_lookup SailIrqUpdate.r_sig_msip s = ('b"0");
  opimm_no_mtimer : Sail.zopz0zIzJ_u (ST.register_lookup SailIrqUpdate.r_mtimecmp s)
    (ST.register_lookup SailIrqUpdate.r_mtime s) = false;
  opimm_no_stce : Sail._get_MEnvcfg_STCE (ST.register_lookup SailIrqUpdate.r_menvcfg s) = ('b"0")
}.

Definition quiescent_irq_state s :=
  ST.register_set SailIrqUpdate.r_mip SailIrqUpdate.sail_zero64 s.

Lemma opimm_fetch_survives_quiescent_setup base size s ram word tr :
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) tr ->
  Forall (ram_read_run_ignores_register SailIrqUpdate.r_mip) tr ->
  Forall (ram_read_run_ignores_register sail_minstret_increment_reg) tr ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) tr.
Proof.
  intros Hrun Hno_mip Hno_latch s0.
  pose proof (register_override_preserves_ram_read_run base size
    SailIrqUpdate.r_mip SailIrqUpdate.sail_zero64 _ _ _ _ _ _ Hrun Hno_mip) as Hirq.
  exact (register_override_preserves_ram_read_run base size sail_minstret_increment_reg
    (retire_gate (quiescent_irq_state s) (ST.register_lookup sail_priv_reg (quiescent_irq_state s)))
    _ _ _ _ _ _ Hirq Hno_latch).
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

Definition active_base_alu_body_state h s c rd :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)) rd
    (base_alu_value c h).

Definition active_base_instruction_info s word instruction reentrant : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := instruction;
     ST.instr_info_executed_instruction := Some instruction;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 word;
     ST.instr_info_compressed := false |}.

(* The common 32-bit fetch and execution shell for instructions that
   return directly from their execution body. *)
Theorem sail_run_hart_active_base_direct base size s ram step_no word instruction
    result s_body reentrant t_irq t_reenter t_fetch t_exec :
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  Sail.ext_decode word = ST.returnM instruction ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  (match result with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run (registers_and_ram_reads base size) (Sail.execute instruction)
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4), ram) result (s_body, ram) t_exec ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram) (ST.Step_Execute (result, active_base_instruction_info s word instruction reentrant))
    (s_body, ram) tr.
Proof.
  intros Hirq Hreenter Hfetch Hdecode Help Hdirect Hexec.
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
  active_step Hexec. destruct result; try contradiction; constructor.
Qed.

Definition active_base_alu_instruction_info s word c rd reentrant : ST.instr_info :=
  active_base_instruction_info s word (sail_base_alu c rd) reentrant.

(* Non-exceptional 32-bit path of the actual active step. Interrupt
   selection and physical fetch are intentionally separate premises. *)
Theorem sail_run_hart_active_base_alu base size h s ram step_no word c rd reentrant
    t_irq t_reenter t_fetch :
  R_xregs h s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_base_alu_instruction_info s word c rd reentrant))
    (active_base_alu_body_state h s c rd, ram) tr.
Proof.
  intros Hx Hirq Hreenter Hfetch Hdecode Help.
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hx_pc : R_xregs h s_pc).
  { intro r. unfold s_pc. rewrite nextpc_write_preserves_xread. apply Hx. }
  destruct (execute_base_alu_body reject_effects c h s_pc rd Hx_pc)
    as [tex Hex].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hex) as Hexec.
  eapply sail_run_hart_active_base_direct;
    [exact Hirq | exact Hreenter | exact Hfetch | exact Hdecode | exact Help | exact I | exact Hexec].
Qed.

Definition active_opimm_body_state h s op imm rs rd :=
  active_base_alu_body_state h s (BaseImm op imm rs) rd.

Definition active_opimm_instruction_info s op imm rs rd reentrant :=
  active_base_alu_instruction_info s (encode_opimm op imm rs rd) (BaseImm op imm rs) rd reentrant.

Corollary sail_run_hart_active_opimm base size h s ram step_no op imm rs rd reentrant
    t_irq t_reenter t_fetch :
  R_xregs h s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base (encode_opimm op imm rs rd)) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_opimm_instruction_info s op imm rs rd reentrant))
    (active_opimm_body_state h s op imm rs rd, ram) tr.
Proof.
  intros Hx Hirq Hreenter Hfetch Help.
  exact (sail_run_hart_active_base_alu base size h s ram step_no
    (encode_opimm op imm rs rd) (BaseImm op imm rs) rd reentrant t_irq t_reenter t_fetch
    Hx Hirq Hreenter Hfetch (sail_decode_opimm op imm rs rd) Help).
Qed.

Local Lemma active_base_alu_body_lookup q h s c rd :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_base_alu_body_state h s c rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_base_alu_body_state, put_sail_nextpc.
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

(* A real Sail macro and a real handwritten macro, with both fetch runs and
   the Sail interrupt-related runs supplied. In contrast with the factored
   programs, this uses [try_step] itself. *)
Theorem base_alu_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word c rd txns tlb ic reentrant
    t_update t_irq t_reenter t_fetch :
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
  fetch_instr cfg h txns (FetchOk 4 word (Some (vm_base_alu c rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_base_alu h c rd tlb ic 4 in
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
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_run_hart_active_base_alu base size h s0 ram step_no word c rd reentrant
    t_irq t_reenter t_fetch Hx0 Hdispatch Hreenter Hfetch Hdecode Help0) as [ta Hbody].
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  set (s_body := active_base_alu_body_state h s0 c rd) in *.
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq).
    { unfold s0, sail_pc. apply (sample_retirement_lookup_other sail_pc_reg). reflexivity. }
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) = bv_add_Z (hart_pc h) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  destruct (decoded_base_alu_hart_and_sail_exact cfg irqs mtime reject_effects h s_pre
    c rd txns 4 word tlb ic base size ram
    Hx_pre Hnext Hempty Hw Hint Hf Hb) as (unused & Hmacro & _).
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_base_alu_body_state. fold s_pre.
    rewrite xwrite_preserves_sail_nextpc, Hnext. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { pose proof (R_xregs_write h s_pre rd (base_alu_value c h) Hx_pre) as Hr.
    intro r. unfold s_body, active_base_alu_body_state.
    fold s_pre. rewrite <- (Hr r).
    unfold h', retire_base_alu, read_xreg, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_base_alu_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_base_alu_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_base_alu_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_base_alu_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_base_alu_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_base_alu, retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_base_alu_instruction_info s0 word c rd reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_base_alu_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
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

(* Discharge the control and interrupt computations for this successful
   profile. The only remaining Sail run supplied is the framed base fetch. *)
Theorem base_alu_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait c rd :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (vm_base_alu c rd) ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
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
    let h' := retire_base_alu h c rd (hart_tlb h) ic 4 in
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
  destruct (base_alu_macro_from_matching_fetch cfg irqs mtime h s s_irq base size ram step_no exit_wait
    word c rd (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Hu' Hi He Hfetch) as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

Corollary opimm_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op imm rs rd :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
  ram_word32 ram pc = word ->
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
    let h' := retire_base_alu h (BaseImm op imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Halign Hbare Hp0 Hp1 Hr0 Hr1 Hfetch.
  apply (base_alu_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait
    (BaseImm op imm rs) rd Hinit Hirq Hempty Hw Hint).
  - exact (ram_opimm_not_compressed ram pc op imm rs rd Hword).
  - unfold pc in Hword. rewrite Hword. apply vm_decode_opimm.
  - unfold pc in Hword. rewrite Hword. apply sail_decode_opimm.
  - exact Halign.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr0.
  - exact Hr1.
  - unfold pc in Hword. now rewrite Hword.
Qed.

Record sail_bare_fetch_profile (s : ST.regstate) (pc : word64) (r : ST.PMA_Region) : Prop := {
  bfp_priv_machine : ST.register_lookup sail_priv_reg s = ST.Machine;
  bfp_non_clint :
    bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pc + 4;
  bfp_non_sig :
    bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pc + 4;
  bfp_no_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  bfp_pma_match :
    Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pc) 4 = Some r;
  bfp_pma_exec : ST.PMA_executable (ST.PMA_Region_attributes r) = true;
  bfp_pmp_off : forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0
}.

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

Theorem base_alu_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait c rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (vm_base_alu c rd) ->
  Sail.ext_decode word = ST.returnM (sail_base_alu c rd) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hnc Hvm Hsail Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (bare_fetch_profile_setup s pc r Hprof) as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s0 := sample_retirement_state (quiescent_irq_state s)).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  eapply (base_alu_bare_quiescent_macro cfg irqs mtime h s base size ram step_no exit_wait c rd
    Hinit Hirq Hempty Hw Hint Hnc Hvm Hsail (aligned4_bit0 pc Hrem) Hbare Hp0 Hp1 Hr2 Hhi Hfetch).
Qed.

Corollary opimm_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op imm rs rd r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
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
    let h' := retire_base_alu h (BaseImm op imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  apply (base_alu_bare_quiescent_macro_full cfg irqs mtime h s base size ram step_no exit_wait
    (BaseImm op imm rs) rd r Hinit Hirq Hempty Hw Hint).
  - exact (ram_opimm_not_compressed ram pc op imm rs rd Hword).
  - unfold pc in Hword. rewrite Hword. apply vm_decode_opimm.
  - unfold pc in Hword. rewrite Hword. apply sail_decode_opimm.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.
