From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ActiveOpImm PCBridge
  ClockBridge HartStateEquiv MachineRegisterEquiv SailIrqUpdate
  PrivEquiv_MretSretMacro BareFetch FetchWordAgreement SailMacro SeqMacro StoreBuffer StepEquiv
  RamReadAdapter WfiEquiv_EntryMacro IrqEquivTimerProfile IrqEquivTrapBoundary
  IrqEquivMtiFullState TryStepIllegal TrapEquivEntry
  EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma R_hart_sync_fetch_cache h s tlb ic :
  R_hart h s -> R_hart (set_icache (set_tlb h tlb) ic) s.
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

Local Lemma sync_apply_trap_is_clock h code tval :
  hart_wait h = false ->
  apply_trap h false code tval = tick_waiting_hart (trap_body_hart h false code tval).
Proof.
  intro Hwait. unfold apply_trap, tick_waiting_hart, trap_body_hart.
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false code tval)
    as [[p pc] cs].
  rewrite Hwait. cbn [set_csr bump_counters bump_counters_with set_counters].
  reflexivity.
Qed.

Local Lemma machine_sync_trap_body_related `{FO : FloatOps} k h s :
  R_hart h s ->
  hart_priv h = PrivM ->
  mstatus_sync_sd (take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h)) =
    take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h) ->
  bv_bit (csr_mstatus (hart_csr h)) 39%N = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38%N = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  let pc := sail_pc s in
  let code := sync_instruction_cause k in
  let tval := sync_instruction_tval k pc in
  let h' := trap_body_hart h false code tval in
  let s' := sync_write_state s pc (Z_to_bv 6 code) tval in
  R_hart h' (put_sail_pc s' (hart_pc h')).
Proof.
  intros Hrel Hpriv Hsd H39 H38 Hlegal Hmode.
  destruct k; cbv zeta.
  - destruct (ecall_trap_handler_R_hart (FO := FO) h s Hrel Hpriv Hsd H39 H38 Hlegal Hmode)
      as (tr & ss & _ & -> & Hbody).
    now rewrite (ecall_machine_code_eq h Hpriv) in Hbody.
  - destruct (ebreak_trap_handler_R_hart (FO := FO) h s Hrel Hpriv Hsd H39 H38 Hlegal Hmode)
      as (tr & ss & _ & -> & Hbody).
    exact Hbody.
Qed.

Local Lemma machine_sync_mtvec_target k h s :
  R_hart h s ->
  hart_priv h = PrivM ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  let code := sync_instruction_cause k in
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) (Z_to_bv 64 code) =
    Some (hart_pc (trap_body_hart h false code (sync_instruction_tval k (sail_pc s)))).
Proof.
  intros Hrel Hpriv Hmode code.
  rewrite (trap_body_hart_pc h code _ Hpriv).
  change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
    (Z_to_bv 64 code) = Some (trap_vector_pc (csr_mtvec (hart_csr h)) false code)).
  rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hrel)).
  destruct Hmode as [Hd | Hv].
  - apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
  - apply tvec_addr_sync_vectored_agrees.
    + now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
    + unfold code. destruct k; vm_compute; reflexivity.
Qed.

Definition sync_instruction_rocqvm (k : MachineSyncInstruction) : Instr :=
  match k with MachineEcall => I_ECall | MachineEbreak => I_EBreak end.

Local Lemma sync_decodes_rocqvm k :
  decode32 (sync_instruction_word k) = Some (sync_instruction_rocqvm k).
Proof. destruct k; vm_compute; reflexivity. Qed.

Local Lemma sync_word_has_base_width k :
  bv_extract 0 2 (sync_instruction_word k) = Z_to_bv 2 3.
Proof. destruct k; apply bv_eq; vm_compute; reflexivity. Qed.

Local Lemma hart_sync_trap_step `{FloatOps} cfg irqs mtime h txns len raw tlb ic k :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (sync_instruction_rocqvm k)) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (sync_instruction_cause k)
      (sync_instruction_tval k (hart_pc h))).
Proof.
  intros Hpriv Hwait Hselect Hfetch. destruct k.
  - pose proof (step_ecall_exact cfg irqs mtime h txns len raw tlb ic Hwait Hselect Hfetch)
      as Hstep.
    change (hart_step cfg irqs mtime h (HBus txns)
      (apply_trap (set_icache (set_tlb h tlb) ic) false 11 (MachineWord.zeros 64))).
    replace (MachineWord.zeros 64) with (Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    now rewrite Hpriv in Hstep.
  - eapply step_ebreak_exact; eassumption.
Qed.

Theorem sync_ecall_ebreak_bare_macro `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait r k :
  R_bare_boundary h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  bv_bit (csr_mstatus (hart_csr h)) 39%N = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38%N = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  ram_word32 ram pc = sync_instruction_word k ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists h' s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_hart h' s'.
Proof.
  intros Hbare HS Hselect Hsd H39 H38 Hlegal Hmode pc hi Hword Halign
    Hplo Hphi Hr4 Hr2 Hri Hprof.
  pose proof (R_bare_boundary_hart _ _ Hbare) as Hrel.
  pose proof (R_bare_boundary_wait _ _ Hbare) as Hwait.
  pose proof (R_bare_boundary_machine _ _ Hbare) as Hmachine.
  pose proof (R_bare_boundary_fetch_bare _ _ Hbare) as Htranslate.
  pose proof (R_hart_sbuf_nil _ _ Hrel) as Hempty.
  destruct (R_bare_boundary_irqs_quiescent _ _ Hbare)
    as [Hmip Hmie Hmsip Hsig_msip Hmtimer Hstce].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (body := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  pose proof (R_hart_quiescent_irq _ _ Hrel) as Hrel_irq.
  pose proof (R_hart_sample_retirement _ _ Hrel_irq) as Hrel0.
  assert (Hframe0 : forall q,
    ST.register_beq q sail_minstret_increment_reg = false ->
    ST.register_beq q r_mip = false ->
    ST.register_lookup q s0 = ST.register_lookup q s).
  { intros q Hsample Hq. unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, update_mip_state_lookup_other. }
  assert (Hpc0 : sail_pc s0 = pc).
  { symmetry. exact (R_hart_pc _ _ Hrel0). }
  assert (Hprof0 : sail_bare_fetch_profile s0 pc r).
  { destruct Hprof. constructor; rewrite ?Hframe0 by reflexivity; assumption. }
  destruct Hprof0 as [Hpriv0 Hclint0 Hsig0 Hhtif0 Hpma0 Hexec0 Hpmp0].
  assert (Hmie0 : ST.register_lookup r_mie s0 = sail_zero64).
  { now rewrite Hframe0 by reflexivity. }
  assert (HS0 : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s0))
    ('b"1") = true).
  { now rewrite Hframe0 by reflexivity. }
  assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3)
    by now rewrite Hword, sync_word_has_base_width.
  assert (Halign2 : bv_bit pc 0 = false).
  { assert (Hmod : bv_unsigned pc mod 4 = 0).
    { rewrite Z.rem_mod_nonneg in Halign by (pose proof (bv_unsigned_in_range 64 pc); lia).
      exact Halign. }
    unfold bv_bit. cbn [Z.of_N].
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4. now rewrite Hmod. }
  destruct (fetch32_bare_ram cfg h ram base size Halign2
    (ram_word32_not_compressed ram pc Hlow) Htranslate Hplo Hphi Hr2 Hri)
    as (ic & Hfetch_vm & Hbus).
  change (fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic)) in Hfetch_vm.
  rewrite Hword, sync_decodes_rocqvm in Hfetch_vm.
  destruct (update_mip_no_irq reject_effects s Hmip Hmsip Hsig_msip Hmtimer Hstce) as [tu Hu].
  destruct (dispatchInterrupt_quiescent_machine_runs base size s0 ram
    (ST.register_lookup sail_priv_reg s0) Hmie0) as [ti Hi].
  destruct (prevent_reentrance_breakpoint_runs_ram base size s0 ram
    (ST.register_lookup sail_priv_reg s0)) as [te He].
  pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hf.
  rewrite Hpc0 in Hf.
  destruct (Hf Hpriv0 Hr4 Halign Hclint0 Hsig0 Hhtif0 Hpma0 Hexec0 Hpmp0 Hlow) as [tf Hfetch].
  rewrite Hword in Hfetch.
  set (h_fetch := set_icache (set_tlb h (hart_tlb h)) ic).
  assert (Hrel_body : R_hart h_fetch body).
  { apply R_hart_sync_fetch_cache, R_hart_put_sail_nextpc. exact Hrel0. }
  assert (Hbody_pc : sail_pc body = sail_pc s0) by apply sail_pc_put_nextpc.
  set (code := sync_instruction_cause k).
  set (tval := sync_instruction_tval k (sail_pc s0)).
  set (h_trap := trap_body_hart h_fetch false code tval).
  set (dest := hart_pc h_trap).
  set (core := sync_write_state body (sail_pc s0) (Z_to_bv 6 code) tval).
  set (s_set := put_sail_nextpc core dest).
  set (s_commit := interrupt_try_step_state s_set).
  assert (Hdest : Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s0)
    (Z_to_bv 64 code) = Some dest).
  { unfold dest, h_trap, code, tval.
    apply (machine_sync_mtvec_target k h_fetch s0).
    - now apply R_hart_sync_fetch_cache.
    - exact Hmachine.
    - exact Hmode. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
    ST.HART_ACTIVE tt) by (eapply R_hart_active; eassumption).
  destruct (sail_machine_sync_active_macro base size s s_irq ram step_no exit_wait k false
    dest tu ti te tf (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu)
    Hactive_irq (R_hart_no_trigger_index _ _ Hrel_irq) Hpriv0 HS0 Hi He Hfetch
    (R_hart_no_landing_pad _ _ Hrel0) Hdest) as [tr Hsail].
  assert (Hrel_commit_core : R_hart h_trap (put_sail_pc core dest)).
  { unfold core, dest, h_trap, tval.
    rewrite <- Hbody_pc.
    apply machine_sync_trap_body_related; try eassumption.
    now apply take_trap_mstatus_pre_preserves_sd. }
  assert (Hrel_commit : R_hart h_trap s_commit).
  { unfold s_commit, s_set. now apply R_hart_nonretiring_pc_commit. }
  assert (Hcfg : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_commit =
    ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s).
  { unfold s_commit, interrupt_try_step_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    unfold s_set. rewrite sail_nextpc_put_nextpc.
    unfold core, body, put_sail_pc, put_sail_nextpc.
    repeat rewrite register_lookup_set_other by reflexivity.
    rewrite sync_write_state_frame by (intro Hneq; discriminate Hneq).
    rewrite register_lookup_set_other by reflexivity.
    now rewrite Hframe0 by reflexivity. }
  assert (Hpriv_commit : ST.register_lookup sail_priv_reg s_commit = ST.Machine).
  { unfold s_commit, interrupt_try_step_state.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    unfold s_set. rewrite sail_nextpc_put_nextpc.
    unfold put_sail_pc, put_sail_nextpc, core.
    rewrite !register_lookup_set_other by reflexivity.
    apply sync_write_state_priv. }
  assert (Hpriv_initial : ST.register_lookup sail_priv_reg s = ST.Machine).
  { rewrite (R_hart_privilege _ _ Hrel), Hmachine. reflexivity. }
  assert (Hfilter : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_commit)
    (ST.register_lookup sail_priv_reg s_commit) = ('b"0")).
  { rewrite Hcfg, Hpriv_commit, <- Hpriv_initial. exact (rb_cy_unfiltered _ _ Hbare). }
  set (h' := tick_waiting_hart h_trap).
  assert (Hstep : hart_step cfg irqs mtime h (HBus (fetch32_txns ram pc)) h').
  { pose proof (hart_sync_trap_step cfg irqs mtime h (fetch32_txns ram pc) 4
      (sync_instruction_word k) (hart_tlb h) ic k Hmachine Hwait Hselect Hfetch_vm) as Hstep.
    unfold h', h_trap, tval, h_fetch. rewrite Hpc0.
    rewrite <- sync_apply_trap_is_clock by exact Hwait. exact Hstep. }
  assert (Hsbuf_trap : hart_sbuf h_trap = []).
  { unfold h_trap, trap_body_hart.
    destruct (take_trap (hart_csr h_fetch) (hart_priv h_fetch) (hart_pc h_fetch) false code tval)
      as [[p trap_pc] cs]. exact Hempty. }
  assert (Hsbuf_end : hart_sbuf h' = []) by exact Hsbuf_trap.
  exists h', (tick_clock_state (interrupt_try_step_state s_set)), tr.
  split.
  - assert (Hsame : set_sbuf h' [] = h') by (destruct h'; cbn in Hsbuf_end; now subst).
    rewrite <- Hsame at 1.
    replace (fetch32_txns ram pc) with
      (hart_event_txns (HBus (fetch32_txns ram pc)) ++ map drain_txn (hart_sbuf h'))%list
      by (cbn [hart_event_txns]; rewrite Hsbuf_end, app_nil_r; reflexivity).
    eapply SeqMacro with (ev := HBus (fetch32_txns ram pc)) (h1 := h') (b1 := ram).
    + exact Hempty.
    + now apply BoundaryBus.
    + exact Hbus.
    + rewrite Hsbuf_end. constructor.
  - split; [exact Hsail |].
    change (R_hart (tick_waiting_hart h_trap) (tick_clock_state s_commit)).
    now apply R_hart_waiting_tick.
Qed.
