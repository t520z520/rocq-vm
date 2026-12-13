From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm RamReadAdapter ClockBridge SeqMacro SailMacro TryStepSuccess
  BareFetch OpImmComposition SailEarlyReturn FetchWordAgreement Bitfield StoreBuffer
  ExecEquiv_Upper DecodeEquiv_Upper ExecEquiv_Branch DecodeEquiv_Branch ActiveOpImm
  UpperBranchComposition DecodeEquiv_Jump ExecEquiv_Jump.
From RocqVM.ISA Require Import PMP Sv39.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Local helper copies (these are [Local] in UpperBranchComposition).  *)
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

Local Lemma put_sail_nextpc_idem s v w :
  put_sail_nextpc (put_sail_nextpc s v) w = put_sail_nextpc s w.
Proof.
  unfold put_sail_nextpc, ST.register_set, sail_nextpc_reg.
  cbn. destruct s. cbn. f_equal.
  apply functional_extensionality. intro r'.
  destruct (ST.register_bitvector_64_beq r' ST.nextPC) eqn:H; reflexivity.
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

Definition jump_target h (imm : bv 21) : word64 :=
  bv_add (hart_pc h) (sext64 imm).

Definition jalr_target h (rs1 : reg_id) (imm : bv 12) : word64 :=
  bv_and (bv_add (read_xreg h rs1) (sext64 imm)) (bv_not (Z_to_bv 64 1)).

(* Exact-state versions of the execution results.  The existential
   statements in ExecEquiv_Jump do not pin the final state syntactically,
   which is needed to identify the macro body state. *)

Local Lemma execute_jal_shape (imm : bv 21) (rd : reg_id) :
  Sail.execute_JAL imm (ST.Regidx rd) =
    ST.Defs.bind (Sail.get_next_pc tt) (fun link =>
      ST.Defs.bind (Sail.get_arch_pc tt) (fun pc =>
        ST.Defs.bind (Sail.jump_to (bv_add pc (sext64 imm))) (fun r =>
          match r with
          | ST.Retire_Success tt =>
              ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) link)
                (fun _ => ST.returnM Sail.RETIRE_SUCCESS)
          | failure => ST.returnM failure
          end))).
Proof. cbn [Sail.execute_JAL]. reflexivity. Qed.

Local Lemma execute_jalr_shape (imm : bv 12) (rs1 rd : reg_id) :
  Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd) =
    ST.Defs.bind (Sail.get_next_pc tt) (fun link =>
      ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
        ST.Defs.bind (Sail.jump_to (sail_jalr_target x imm)) (fun r =>
          match r with
          | ST.Retire_Success tt =>
              ST.Defs.bind (Sail.update_elp_state (ST.Regidx rs1)) (fun _ =>
                ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) link)
                  (fun _ => ST.returnM Sail.RETIRE_SUCCESS))
          | failure => ST.returnM failure
          end))).
Proof.
  cbn [Sail.execute_JALR]. unfold sail_jalr_target.
  reflexivity.
Qed.

Local Lemma execute_jal_exact fallback h s (imm : bv 21) (rd : reg_id) len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  aligned_jump (jump_target h imm) ->
  exists tr,
    sail_run (with_registers fallback) (Sail.execute_JAL imm (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (put_sail_nextpc s (jump_target h imm)) rd (sail_nextpc s)) tr.
Proof.
  intros Hpc HR Hnext Halign.
  rewrite execute_jal_shape.
  destruct (sail_get_next_pc_runs fallback s) as [tlink Hlink].
  destruct (sail_get_arch_pc_runs fallback s) as [tpc Hpc_run].
  destruct (sail_aligned_jump_runs fallback s (jump_target h imm) Halign)
    as [tj Hjump].
  destruct (sail_wX_bits_runs fallback
    (put_sail_nextpc s (jump_target h imm)) rd
    (sail_nextpc s)) as [tw Hw].
  exists (tlink ++ (tpc ++ (tj ++ (tw ++ []))))%list.
  eapply sail_run_bind; [exact Hlink |].
  eapply sail_run_bind; [exact Hpc_run |].
  eapply sail_run_bind.
  { unfold R_pc in Hpc. rewrite <- Hpc. exact Hjump. }
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.

Local Lemma execute_jalr_exact fallback h s (imm : bv 12) (rs1 rd : reg_id) len :
  R_pc h s ->
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  aligned_jump (sail_jalr_target (read_xreg h rs1) imm) ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (put_sail_nextpc s (sail_jalr_target (read_xreg h rs1) imm)) rd
        (sail_nextpc s)) tr.
Proof.
  intros Hpc HR Hnext Halign.
  rewrite execute_jalr_shape.
  destruct (sail_get_next_pc_runs fallback s) as [tlink Hlink].
  destruct (sail_rX_bits_runs fallback s rs1) as [trx Hrx].
  destruct (sail_aligned_jump_runs fallback s
    (sail_jalr_target (read_xreg h rs1) imm) Halign) as [tj Hjump].
  destruct (sail_wX_bits_runs fallback
    (put_sail_nextpc s (sail_jalr_target (read_xreg h rs1) imm)) rd
    (sail_nextpc s)) as [tw Hw].
  exists (tlink ++ (trx ++ (tj ++ (tw ++ []))))%list.
  eapply sail_run_bind with (tr1 := tlink) (tr2 := trx ++ (tj ++ (tw ++ [])));
    [exact Hlink |].
  eapply sail_run_bind with (tr1 := trx) (tr2 := tj ++ (tw ++ []));
    [exact Hrx |].
  eapply sail_run_bind with (tr1 := tj) (tr2 := tw ++ []).
  { rewrite <- (HR rs1). exact Hjump. }
  rewrite update_elp_state_disabled.
  eapply sail_run_bind with (tr1 := []) (tr2 := tw ++ []);
    [constructor |].
  eapply sail_run_bind with (tr1 := tw) (tr2 := []);
    [exact Hw |].
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Jump active body.                                                   *)
(* ------------------------------------------------------------------ *)

Definition active_jal_body_state h s (imm : bv 21) (rd : reg_id) : ST.regstate :=
  let s_pre := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4) in
  sail_xwrite (put_sail_nextpc s_pre (jump_target h imm)) rd (sail_nextpc s_pre).

Definition active_jalr_body_state h s (imm : bv 12) (rs1 rd : reg_id) : ST.regstate :=
  let s_pre := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4) in
  sail_xwrite (put_sail_nextpc s_pre (sail_jalr_target (read_xreg h rs1) imm)) rd
    (sail_nextpc s_pre).

Local Lemma active_jal_body_nextpc h s (imm : bv 21) (rd : reg_id) :
  sail_nextpc (active_jal_body_state h s imm rd) = jump_target h imm.
Proof.
  unfold active_jal_body_state.
  rewrite xwrite_preserves_sail_nextpc, sail_nextpc_put_nextpc. reflexivity.
Qed.

Local Lemma active_jalr_body_nextpc h s (imm : bv 12) (rs1 rd : reg_id) :
  sail_nextpc (active_jalr_body_state h s imm rs1 rd) = jalr_target h rs1 imm.
Proof.
  unfold active_jalr_body_state, jalr_target.
  rewrite xwrite_preserves_sail_nextpc, sail_nextpc_put_nextpc.
  apply jalr_target_eq.
Qed.

Local Lemma active_jal_body_lookup q h s (imm : bv 21) (rd : reg_id) :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_jal_body_state h s imm rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_jal_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  rewrite register_lookup_set_other by exact Hpc.
  now rewrite register_lookup_set_other by exact Hpc.
Qed.

Local Lemma active_jalr_body_lookup q h s (imm : bv 12) (rs1 rd : reg_id) :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_jalr_body_state h s imm rs1 rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_jalr_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  rewrite register_lookup_set_other by exact Hpc.
  now rewrite register_lookup_set_other by exact Hpc.
Qed.

Theorem sail_run_hart_active_jal base size h s ram step_no word
    (imm : bv 21) (rd : reg_id) reentrant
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
  Sail.ext_decode word = ST.returnM (ST.JAL (imm, ST.Regidx rd)) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  aligned_jump (jump_target h imm) ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute
       (ST.Retire_Success tt,
        upper_instruction_info_ins s word (ST.JAL (imm, ST.Regidx rd)) reentrant))
    (active_jal_body_state h s imm rd, ram) tr.
Proof.
  intros Hpc Hx Hirq Hreenter Hfetch Hdecode Help Halign.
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
  destruct (execute_jal_exact reject_effects h s_pc imm rd 4 Hpc_pc Hx_pc Hnext Halign)
    as (tex & Hex0).
  assert (Hex : sail_run (with_registers reject_effects)
    (Sail.execute (ST.JAL (imm, ST.Regidx rd))) s_pc Sail.RETIRE_SUCCESS
    (active_jal_body_state h s imm rd) tex).
  { change (sail_run (with_registers reject_effects)
      (Sail.execute_JAL imm (ST.Regidx rd)) s_pc Sail.RETIRE_SUCCESS
      (active_jal_body_state h s imm rd) tex).
    unfold active_jal_body_state. fold s_pc. exact Hex0. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hex) as Hexec.
  destruct (sail_run_hart_active_ins base size s ram step_no word
    (ST.JAL (imm, ST.Regidx rd)) (active_jal_body_state h s imm rd) reentrant
    t_irq t_reenter t_fetch tex Hirq Hreenter Hfetch Hdecode Help Hexec) as [tr Hrun].
  exists tr. exact Hrun.
Qed.

Theorem sail_run_hart_active_jalr base size h s ram step_no word
    (imm : bv 12) (rs1 rd : reg_id) reentrant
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
  Sail.ext_decode word = ST.returnM (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  aligned_jump (jalr_target h rs1 imm) ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute
       (ST.Retire_Success tt,
        upper_instruction_info_ins s word (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) reentrant))
    (active_jalr_body_state h s imm rs1 rd, ram) tr.
Proof.
  intros Hpc Hx Hirq Hreenter Hfetch Hdecode Help Halign.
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
  assert (Halign' : aligned_jump (sail_jalr_target (read_xreg h rs1) imm)).
  { unfold jalr_target in Halign. rewrite jalr_target_eq. exact Halign. }
  destruct (execute_jalr_exact reject_effects h s_pc imm rs1 rd 4 Hpc_pc Hx_pc Hnext Halign')
    as (tex & Hex0).
  assert (Hex : sail_run (with_registers reject_effects)
    (Sail.execute (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd))) s_pc Sail.RETIRE_SUCCESS
    (active_jalr_body_state h s imm rs1 rd) tex).
  { change (sail_run (with_registers reject_effects)
      (Sail.execute_JALR imm (ST.Regidx rs1) (ST.Regidx rd)) s_pc Sail.RETIRE_SUCCESS
      (active_jalr_body_state h s imm rs1 rd) tex).
    unfold active_jalr_body_state. fold s_pc. exact Hex0. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hex) as Hexec.
  destruct (sail_run_hart_active_ins base size s ram step_no word
    (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) (active_jalr_body_state h s imm rs1 rd)
    reentrant t_irq t_reenter t_fetch tex Hirq Hreenter Hfetch Hdecode Help Hexec) as [tr Hrun].
  exists tr. exact Hrun.
Qed.

Definition retire_jal h (imm : bv 21) (rd : reg_id) tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (bv_add_Z (hart_pc h) len))
    (jump_target h imm).

Definition retire_jalr h (imm : bv 12) (rs1 rd : reg_id) tlb ic len :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (bv_add_Z (hart_pc h) len))
    (jalr_target h rs1 imm).

Lemma hart_jal_step `{FloatOps} cfg irqs mtime h (imm : bv 21) (rd : reg_id)
    txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_JAL rd (sext64 imm))) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_jal h imm rd tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_jal, jump_target.
  eapply Step_Jump with (ins := I_JAL rd (sext64 imm)) (rd := rd)
    (target := bv_add (hart_pc h) (sext64 imm)).
  - exact Hw.
  - exact Hi.
  - exact Hfetch.
  - left. exists (sext64 imm). split; reflexivity.
Qed.

Lemma hart_jalr_step `{FloatOps} cfg irqs mtime h (imm : bv 12) (rs1 rd : reg_id)
    txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_JALR rd rs1 (sext64 imm))) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_jalr h imm rs1 rd tlb ic len).
Proof.
  intros Hw Hi Hfetch. unfold retire_jalr, jalr_target.
  eapply Step_Jump with (ins := I_JALR rd rs1 (sext64 imm)) (rd := rd)
    (target := bv_and (bv_add (read_xreg h rs1) (sext64 imm)) (bv_not (Z_to_bv 64 1))).
  - exact Hw.
  - exact Hi.
  - exact Hfetch.
  - right. exists rs1, (sext64 imm). split; reflexivity.
Qed.

Local Lemma read_xreg_retire_jal h (imm : bv 21) (rd : reg_id) tlb ic len r :
  read_xreg (retire_jal h imm rd tlb ic len) r =
  read_xreg (write_xreg h rd (bv_add_Z (hart_pc h) len)) r.
Proof.
  unfold retire_jal, retire_to, set_csr, set_pc, set_tlb, set_icache, read_xreg, write_xreg.
  cbn. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Local Lemma read_xreg_retire_jalr h (imm : bv 12) (rs1 rd : reg_id) tlb ic len r :
  read_xreg (retire_jalr h imm rs1 rd tlb ic len) r =
  read_xreg (write_xreg h rd (bv_add_Z (hart_pc h) len)) r.
Proof.
  unfold retire_jalr, retire_to, set_csr, set_pc, set_tlb, set_icache, read_xreg, write_xreg.
  cbn. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.

Theorem jump_macro_from_matching_fetch_jal `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word (imm : bv 21) (rd : reg_id)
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
  fetch_instr cfg h txns (FetchOk 4 word (Some (I_JAL rd (sext64 imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word = ST.returnM (ST.JAL (imm, ST.Regidx rd)) ->
  aligned_jump (jump_target h imm) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_jal h imm rd tlb ic 4 in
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
  destruct (sail_run_hart_active_jal base size h s0 ram step_no word imm rd reentrant
    t_irq t_reenter t_fetch Hpc0 Hx0 Hdispatch Hreenter Hfetch Hdecode Help0 Htarget) as [ta Hbody].
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  set (s_body := active_jal_body_state h s0 imm rd) in *.
  assert (Hpc_pre : R_pc h s_pre).
  { unfold R_pc in *. unfold s_pre. rewrite sail_pc_put_nextpc. exact Hpc0. }
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc0. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    rewrite Hpc0.
    change (bv_add (sail_pc s0) (Z_to_bv 64 4) = bv_add_Z (sail_pc s0) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_jal, retire_to, write_xreg, set_csr, set_pc, set_tlb, set_icache.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { pose proof (hart_jal_step cfg irqs mtime h imm rd txns 4 word tlb ic
      Hw Hint Hf) as Hstep.
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body. rewrite active_jal_body_nextpc.
    unfold h', retire_jal, retire_to, set_csr, set_pc, set_tlb, set_icache. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { intro r. unfold s_body, active_jal_body_state. fold s_pre. unfold h'.
    assert (Hlink : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4) by exact Hnext.
    rewrite Hlink.
    rewrite (read_xreg_retire_jal h imm rd tlb ic 4 r).
    apply (R_xregs_write h (put_sail_nextpc s_pre (jump_target h imm)) rd
      (bv_add_Z (hart_pc h) 4)).
    intro q. unfold s_pre. rewrite !nextpc_write_preserves_xread. exact (Hx0 q). }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_jal_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_jal_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_jal_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_jal_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_jal_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_jal, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body
    (upper_instruction_info_ins s0 word (ST.JAL (imm, ST.Regidx rd)) reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_jal_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

Theorem jump_macro_from_matching_fetch_jalr `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word (imm : bv 12) (rs1 rd : reg_id)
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
  fetch_instr cfg h txns (FetchOk 4 word (Some (I_JALR rd rs1 (sext64 imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word = ST.returnM (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) ->
  aligned_jump (jalr_target h rs1 imm) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  let h' := retire_jalr h imm rs1 rd tlb ic 4 in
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
  destruct (sail_run_hart_active_jalr base size h s0 ram step_no word imm rs1 rd reentrant
    t_irq t_reenter t_fetch Hpc0 Hx0 Hdispatch Hreenter Hfetch Hdecode Help0 Htarget) as [ta Hbody].
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  set (s_body := active_jalr_body_state h s0 imm rs1 rd) in *.
  assert (Hpc_pre : R_pc h s_pre).
  { unfold R_pc in *. unfold s_pre. rewrite sail_pc_put_nextpc. exact Hpc0. }
  assert (Hx_pre : R_xregs h s_pre).
  { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hnext : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4).
  { unfold R_pc in Hpc0. unfold s_pre. rewrite sail_nextpc_put_nextpc.
    rewrite Hpc0.
    change (bv_add (sail_pc s0) (Z_to_bv 64 4) = bv_add_Z (sail_pc s0) 4).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_jalr, retire_to, write_xreg, set_csr, set_pc, set_tlb, set_icache.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram).
  { pose proof (hart_jalr_step cfg irqs mtime h imm rs1 rd txns 4 word tlb ic
      Hw Hint Hf) as Hstep.
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body. rewrite active_jalr_body_nextpc.
    unfold h', retire_jalr, retire_to, set_csr, set_pc, set_tlb, set_icache. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { intro r. unfold s_body, active_jalr_body_state. fold s_pre. unfold h'.
    assert (Hlink : sail_nextpc s_pre = bv_add_Z (hart_pc h) 4) by exact Hnext.
    rewrite Hlink.
    rewrite (read_xreg_retire_jalr h imm rs1 rd tlb ic 4 r).
    apply (R_xregs_write h (put_sail_nextpc s_pre (sail_jalr_target (read_xreg h rs1) imm)) rd
      (bv_add_Z (hart_pc h) 4)).
    intro q. unfold s_pre. rewrite !nextpc_write_preserves_xread. exact (Hx0 q). }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_jalr_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_jalr_body_lookup, sample_retirement_lookup_other
      by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_jalr_body_lookup, sample_retirement_lookup_other by solve_active_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_jalr_body_lookup, !sample_retirement_lookup_other by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_jalr_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_jalr, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body
    (upper_instruction_info_ins s0 word (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) reentrant)
    t_update ta (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_jalr_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

Lemma encode_jal_low_two imm20 rd :
  bv_extract 0 2 (encode_jal imm20 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_jal.
  rewrite (extract_concat_low 1%N 31%N) by lia.
  rewrite (extract_concat_low 10%N 21%N) by lia.
  rewrite (extract_concat_low 1%N 20%N) by lia.
  rewrite (extract_concat_low 8%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Lemma encode_jalr_low_two imm12 rs1 rd :
  bv_extract 0 2 (encode_jalr imm12 rs1 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_jalr.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Theorem jump_bare_quiescent_macro_jal `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 21) (rd : reg_id) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (I_JAL rd (sext64 imm)) ->
  Sail.ext_decode word = ST.returnM (ST.JAL (imm, ST.Regidx rd)) ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jump_target h imm) ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  exists ic s' tr,
    let h' := retire_jal h imm rd (hart_tlb h) ic 4 in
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
  destruct (jump_macro_from_matching_fetch_jal cfg irqs mtime h s s_irq base size ram step_no
    exit_wait word imm rd (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Htarget Hu' Hi He Hfetch) as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

Theorem jump_bare_quiescent_macro_jalr `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 12) (rs1 rd : reg_id) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := ram_word32 ram pc in
  is_compressed (ram_half ram pc) = false ->
  decode32 word = Some (I_JALR rd rs1 (sext64 imm)) ->
  Sail.ext_decode word = ST.returnM (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd)) ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jalr_target h rs1 imm) ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  exists ic s' tr,
    let h' := retire_jalr h imm rs1 rd (hart_tlb h) ic 4 in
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
  destruct (jump_macro_from_matching_fetch_jalr cfg irqs mtime h s s_irq base size ram step_no
    exit_wait word imm rs1 rd (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hempty Hwait Hint Hf Hb
    Hdecoded Htarget Hu' Hi He Hfetch) as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

Corollary jump_bare_quiescent_macro_full_jal `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm20 : bv 20) (rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_jal imm20 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jump_target h (bv_concat 21 imm20 (Z_to_bv 1 0))) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_jal h (bv_concat 21 imm20 (Z_to_bv 1 0)) rd (hart_tlb h) ic 4 in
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
    apply encode_jal_low_two. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  eapply (jump_bare_quiescent_macro_jal cfg irqs mtime h s base size ram step_no exit_wait
    (bv_concat 21 imm20 (Z_to_bv 1 0)) rd
    Hinit Hirq Hempty Hw Hint).
  - exact Hnc.
  - unfold pc in *. rewrite Hword. apply vm_decode_jal.
  - unfold pc in *. rewrite Hword. apply sail_decode_jal.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr2.
  - exact Hhi.
  - exact Htarget.
  - exact Hfetch.
Qed.

Corollary jump_bare_quiescent_macro_full_jalr `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm12 : bv 12) (rs1 rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_jalr imm12 rs1 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jalr_target h rs1 imm12) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_jalr h imm12 rs1 rd (hart_tlb h) ic 4 in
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
    apply encode_jalr_low_two. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption.
    apply (not_compressed_low2 ram pc Hnc). }
  eapply (jump_bare_quiescent_macro_jalr cfg irqs mtime h s base size ram step_no exit_wait
    imm12 rs1 rd Hinit Hirq Hempty Hw Hint).
  - exact Hnc.
  - unfold pc in *. rewrite Hword. apply vm_decode_jalr.
  - unfold pc in *. rewrite Hword. apply sail_decode_jalr.
  - exact (aligned4_bit0 pc Hrem).
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr2.
  - exact Hhi.
  - exact Htarget.
  - exact Hfetch.
Qed.

(** Convenience aliases with the unsuffixed names.  The two concrete
    instruction shapes are [jump_*_jal] and [jump_*_jalr]. *)
Definition jump_macro_from_matching_fetch `{H : FloatOps} :=
  @jump_macro_from_matching_fetch_jal H.
Definition jump_bare_quiescent_macro `{H : FloatOps} :=
  @jump_bare_quiescent_macro_jal H.
Definition jump_bare_quiescent_macro_full `{H : FloatOps} :=
  @jump_bare_quiescent_macro_full_jal H.
