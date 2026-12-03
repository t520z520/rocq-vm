From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode IntArith.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm RamReadAdapter ClockBridge SeqMacro SailMacro
  TryStepSuccess BareFetch OpImmComposition SailEarlyReturn FetchWordAgreement Bitfield
  StoreBuffer ExecEquiv_Upper DecodeEquiv_Upper ExecEquiv_Branch DecodeEquiv_Branch
  ActiveOpImm UpperBranchComposition DecodeEquiv_Jump ExecEquiv_Jump
  JumpComposition JumpAlignment HalfwordJumpComposition.
From RocqVM.ISA Require Import PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailPostlude SailIrqUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Symbolic BTYPE body for a halfword-aligned taken target.            *)
(* ------------------------------------------------------------------ *)

Local Lemma branch_shape_halfword imm (rs1 rs2 : reg_id) op :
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

(* The fallthrough case is the same checked path as the aligned proof.  Only
   the taken case needs the bit-0 target check and actual [misa.C]. *)
Theorem execute_branch_halfword_exact fallback h s (imm : bv 13)
    (rs1 rs2 : reg_id) op len :
  (forall T (e : ST.exception) st, fallback T (SI.ExtraOutcome e) st = None) ->
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  let taken := branch_taken h op rs1 rs2 in
  let target := branch_target h imm in
  (taken = true -> @access_vec_dec 64 target 0 = Z_to_bv 1 0) ->
  (taken = true -> sail_misa_c_enabled s) ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_BTYPE imm (ST.Regidx rs2) (ST.Regidx rs1) op)
      s Sail.RETIRE_SUCCESS
      (if taken then put_sail_nextpc s target else s) tr.
Proof.
  intros Hnoextra Hpc HR Hfall taken target Htarget Hcm.
  rewrite branch_shape_halfword.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  assert (Hv : sail_branch_test op (sail_xread s rs1) (sail_xread s rs2) = taken).
  { unfold taken, branch_taken. rewrite branch_test_agrees, <- !HR. reflexivity. }
  assert (Htest : sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
        ST.returnM (sail_branch_test op x y))))
    s taken s (tr1 ++ (tr2 ++ []))).
  { eapply sail_run_bind; [exact Hr1 |].
    eapply sail_run_bind; [exact Hr2 |].
    rewrite <- Hv. constructor. }
  destruct taken eqn:Ht.
  - destruct (sail_get_arch_pc_runs fallback s) as [tpc Hread].
    destruct (sail_halfword_jump_runs_any fallback s target Hnoextra
      (Htarget eq_refl) (Hcm eq_refl)) as [tj Hjump].
    exists ((tr1 ++ (tr2 ++ [])) ++ (tpc ++ tj)).
    eapply sail_run_bind; [exact Htest |].
    eapply sail_run_bind; [exact Hread |].
    unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump.
  - exists ((tr1 ++ (tr2 ++ [])) ++ []).
    eapply sail_run_bind; [exact Htest | constructor].
Qed.

(* ------------------------------------------------------------------ *)
(* Active-path BTYPE body.                                             *)
(* ------------------------------------------------------------------ *)

Local Lemma put_sail_nextpc_idem_branch s v w :
  put_sail_nextpc (put_sail_nextpc s v) w = put_sail_nextpc s w.
Proof.
  unfold put_sail_nextpc, ST.register_set, sail_nextpc_reg.
  cbn.
  destruct s. cbn.
  f_equal.
  apply functional_extensionality. intro r'.
  destruct (ST.register_bitvector_64_beq r' ST.nextPC) eqn:H; reflexivity.
Qed.

Theorem sail_run_hart_active_branch_halfword base size h s ram step_no word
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
  (branch_taken h op rs1 rs2 = true ->
    @access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0) ->
  (branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s) ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute
       (ST.Retire_Success tt,
        upper_instruction_info_ins s word
          (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) reentrant))
    (active_branch_body_state h s imm rs1 rs2 op, ram) tr.
Proof.
  intros Hpc Hx Hirq Hreenter Hfetch Hdecode Help Htarget Hcm.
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
  assert (Hcm_pc : branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s_pc).
  { intro Ht. unfold s_pc. apply sail_misa_c_enabled_put_sail_nextpc. apply Hcm. exact Ht. }
  destruct (execute_branch_halfword_exact reject_effects h s_pc imm rs1 rs2 op 4
    (fun T e st => eq_refl) Hpc_pc Hx_pc Hnext Htarget Hcm_pc) as [tex Hex0].
  assert (Hend : (if branch_taken h op rs1 rs2
      then put_sail_nextpc s_pc (branch_target h imm) else s_pc) =
    active_branch_body_state h s imm rs1 rs2 op).
  { unfold active_branch_body_state, s_pc.
    destruct (branch_taken h op rs1 rs2) eqn:Ht; cbn [put_sail_nextpc].
    - apply put_sail_nextpc_idem_branch.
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

(* ------------------------------------------------------------------ *)
(* Local copies of helpers that are [Local] in UpperBranchComposition. *)
(* ------------------------------------------------------------------ *)

Local Lemma strict_run_under_registers_halfword_branch base size A (m : ST.M A)
    st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Local Lemma registered_ram_reads_run_sound_halfword_branch base size A (m : ST.M A)
    st v st' tr :
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr ->
  bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd st) (snd st').
Proof.
  intro Hrun.
  assert (Hstrict : sail_run (registers_and_ram_reads base size) m st v st' tr).
  { apply (sail_run_embed
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (registers_and_ram_reads base size) (fun x => x)); [|exact Hrun].
    intros U oc [s ram] a p H. destruct oc; exact H. }
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hstrict)).
Qed.

Local Ltac solve_active_frame_branch :=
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

Local Lemma active_branch_body_lookup_halfword q h s (imm : bv 13)
    (rs1 rs2 : reg_id) (op : ST.bop) :
  ST.register_beq q sail_nextpc_reg = false ->
  ST.register_lookup q (active_branch_body_state h s imm rs1 rs2 op) =
    ST.register_lookup q s.
Proof.
  intros Hpc. unfold active_branch_body_state, put_sail_nextpc.
  now apply register_lookup_set_other.
Qed.

(* ------------------------------------------------------------------ *)
(* Matching-fetch macro for halfword-aligned taken branches.           *)
(* ------------------------------------------------------------------ *)

Theorem branch_macro_from_matching_fetch_halfword `{FloatOps} cfg irqs mtime h s s_irq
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
  (branch_taken h op rs1 rs2 = true ->
    @access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0) ->
  (branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s_irq) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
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
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hw Hint Hf Hb Hdecode Htarget Hcm
    Hupdate s0 p Hdispatch Hreenter Hfetch h'.
  assert (Hpc0 : R_pc h s0).
  { unfold R_pc in *. unfold s0, sail_pc. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hpc. }
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hcm0 : branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s0).
  { intro Ht. unfold s0. apply sail_misa_c_enabled_sample. apply Hcm. exact Ht. }
  destruct (sail_run_hart_active_branch_halfword base size h s0 ram step_no word imm rs1 rs2 op
    reentrant t_irq t_reenter t_fetch Hpc0 Hx0 Hdispatch Hreenter Hfetch Hdecode Help0
    Htarget Hcm0) as [ta Hbody].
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
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_branch_body_lookup_halfword,
      sample_retirement_lookup_other by solve_active_frame_branch. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body =
      None).
  { unfold s_body, s0. now rewrite active_branch_body_lookup_halfword,
      sample_retirement_lookup_other by solve_active_frame_branch. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_branch_body_lookup_halfword, sample_retirement_lookup_other
      by solve_active_frame_branch; assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_branch_body_lookup_halfword, !sample_retirement_lookup_other
      by solve_active_frame_branch.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq)
      Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_branch_body_lookup_halfword by solve_active_frame_branch.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_branch, retire_to. destruct (branch_taken h op rs1 rs2); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body
    (upper_instruction_info_ins s0 word
      (ST.BTYPE (imm, ST.Regidx rs2, ST.Regidx rs1, op)) reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers_halfword_branch base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers_halfword_branch base size _ _ _ _ _ _ Hbody)
    Hactive_body Hnone_body Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr)
    as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_branch_body_lookup_halfword, sample_retirement_lookup_other in HT by
    solve_active_frame_branch.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound_halfword_branch base size _ _ _ _ _ _ Hsail).
Qed.

(* ------------------------------------------------------------------ *)
(* Bare quiescent wrapper for halfword-aligned taken branches.         *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread_halfword_branch s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state.
  rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma quiescent_irq_preserves_opimm_state_halfword_branch h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread_halfword_branch. apply Hx.
  - unfold R_counters, quiescent_irq_state in *.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma bare_fetch_profile_setup_halfword_branch s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity;
    assumption.
Qed.

Theorem branch_bare_quiescent_macro_halfword `{FloatOps} cfg irqs mtime h s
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
  (branch_taken h op rs1 rs2 = true ->
    @access_vec_dec 64 (branch_target h imm) 0 = Z_to_bv 1 0) ->
  (branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s) ->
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
    Halign Hbare Hplo Hphi Hb1 Hhi Htarget Hcm [tf Hfetch].
  set (s_irq := quiescent_irq_state s).
  assert (Hx_irq : R_opimm_initial h s_irq)
    by (now apply quiescent_irq_preserves_opimm_state_halfword_branch).
  destruct Hx_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  assert (Hcm_irq : branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s_irq).
  { intro Ht. unfold s_irq. apply sail_misa_c_enabled_quiescent. apply Hcm. exact Ht. }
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
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnon Hbare Hplo Hphi Hb1 Hhi)
    as (ic & Hf & Hb).
  unfold word, pc in Hvm. rewrite Hvm in Hf.
  destruct (branch_macro_from_matching_fetch_halfword cfg irqs mtime h s s_irq base size ram
    step_no exit_wait word imm rs1 rs2 op (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Htarget Hcm_irq Hu' Hi He Hfetch) as
    (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

(* ------------------------------------------------------------------ *)
(* Encoded-word corollary: the branch immediate's low bit is forced    *)
(* to zero, so target bit 0 follows from PC alignment alone.           *)
(* ------------------------------------------------------------------ *)

Local Lemma branch_encoded_target_bit0 h (imm12 : bv 12) :
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  @access_vec_dec 64 (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0))) 0 =
    Z_to_bv 1 0.
Proof.
  intro Hpc.
  rewrite Z.rem_mod_nonneg in Hpc by
    (pose proof (bv_unsigned_in_range 64 (hart_pc h)); lia).
  assert (Hpc' : bv_wrap 1 (bv_unsigned (hart_pc h)) = 0).
  { pose proof (Z.div_mod (bv_unsigned (hart_pc h)) 4 ltac:(lia)) as Hd.
    rewrite Hpc, Z.add_0_r in Hd.
    change (bv_unsigned (hart_pc h) mod 2 = 0).
    replace (bv_unsigned (hart_pc h)) with
      ((2 * (bv_unsigned (hart_pc h) / 4)) * 2) at 1 by lia.
    apply Z.mod_mul. lia. }
  set (imm := bv_concat 13 imm12 (Z_to_bv 1 0)).
  assert (Himm : bv_wrap 1 (bv_unsigned imm) = 0).
  { unfold imm. rewrite (concat_unsigned_add 12 1).
    change ((bv_unsigned imm12 * 2 + 0) mod 2 = 0).
    rewrite Z.add_0_r. apply Z.mod_mul. lia. }
  assert (Hsigned : bv_wrap 1 (bv_signed imm) = 0).
  { unfold bv_signed, bv_swrap.
    rewrite <- (bv_wrap_sub_idemp_l 1).
    rewrite (bv_wrap_bv_wrap 1 13) by lia.
    rewrite bv_wrap_sub_idemp_l, Z.add_simpl_r. exact Himm. }
  change (bv_extract 0 1 (branch_target h imm) = Z_to_bv 1 0).
  unfold branch_target, sext64.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_add_unsigned.
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  rewrite bv_sign_extend_unsigned.
  rewrite <- (bv_wrap_add_idemp 1).
  rewrite (bv_wrap_bv_wrap 1 64) by lia.
  now rewrite Hpc', Hsigned.
Qed.

Local Lemma aligned4_bit0_halfword_branch (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma not_compressed_low2_halfword_branch ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

Corollary branch_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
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
  (branch_taken h op rs1 rs2 = true -> sail_misa_c_enabled s) ->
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
    Hcm Hprof.
  pose proof (bare_fetch_profile_setup_halfword_branch s pc r Hprof)
    as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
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
    apply (not_compressed_low2_halfword_branch ram pc Hnc). }
  eapply (branch_bare_quiescent_macro_halfword cfg irqs mtime h s base size ram step_no
    exit_wait (bv_concat 13 imm12 (Z_to_bv 1 0)) rs1 rs2 op
    Hinit Hirq Hempty Hw Hint).
  - exact Hnc.
  - unfold pc in *. rewrite Hword. apply vm_decode_branch.
  - unfold pc in *. rewrite Hword. apply sail_decode_branch.
  - exact (aligned4_bit0_halfword_branch pc Hrem).
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr2.
  - exact Hhi.
  - intros _. apply branch_encoded_target_bit0. exact Hrem.
  - exact Hcm.
  - exact Hfetch.
Qed.
