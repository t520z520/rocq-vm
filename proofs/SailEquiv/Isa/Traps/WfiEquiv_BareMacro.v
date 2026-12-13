From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ActiveOpImm PCBridge
  ClockBridge HartStateEquiv SailIrqUpdate PrivEquiv_MretSretMacro BareFetch
  FetchWordAgreement WfiEquiv WfiEquiv_EntryMacro WfiEquiv_ActiveBody WfiBoundary
  SailMacro SeqMacro StepEquiv RamReadAdapter.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma R_hart_set_translation_cache h s tlb ic :
  R_hart h s -> R_hart (set_icache (set_tlb h tlb) ic) s.
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

Local Lemma use_standard_ram_handler base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects)) m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

(* This profile supplies the two protection checks for each VM halfword
   and the common four-byte executable Sail region. WFI itself does not
   modify registers or memory until the waiting round is accounted. *)
Theorem wfi_bare_entry_macro `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait r :
  R_bare_boundary h s ->
  cfg_wfi_is_nop cfg = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  ram_word32 ram pc = wfi_base_word ->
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
      step_no exit_wait (fun _ => true) s ram true s' ram tr /\
    R_hart h' s' /\ R_wfi_boundary h' s'.
Proof.
  intros Hbare Hnop Hselect pc hi Hword Halign Hplo Hphi Hr4 Hr2 Hri Hprof.
  pose proof (R_bare_boundary_hart _ _ Hbare) as Hrel.
  pose proof (R_bare_boundary_wait _ _ Hbare) as Hwait.
  pose proof (R_bare_boundary_machine _ _ Hbare) as Hmachine.
  pose proof (R_bare_boundary_fetch_bare _ _ Hbare) as Htranslate.
  pose proof (R_hart_sbuf_nil _ _ Hrel) as Hempty.
  destruct (R_bare_boundary_irqs_quiescent _ _ Hbare)
    as [Hmip Hmie Hmsip Hsig_msip Hmtimer Hstce].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (s_body := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  pose proof (R_hart_quiescent_irq _ _ Hrel) as Hrel_irq.
  pose proof (R_hart_sample_retirement _ _ Hrel_irq) as Hrel0.
  assert (Hframe0 : forall q,
    ST.register_beq q sail_minstret_increment_reg = false ->
    ST.register_beq q r_mip = false ->
    ST.register_lookup q s0 = ST.register_lookup q s).
  { intros q Hsample Hq. unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, update_mip_state_lookup_other. }
  destruct Hprof as [Hp Hclint Hsig Hhtif Hpma Hexec Hpmp].
  assert (Hpc0 : sail_pc s0 = pc).
  { symmetry. exact (R_hart_pc _ _ Hrel0). }
  assert (Hprof0 : sail_bare_fetch_profile s0 pc r).
  { constructor; rewrite ?Hframe0 by reflexivity; assumption. }
  destruct Hprof0 as [Hp0 Hclint0 Hsig0 Hhtif0 Hpma0 Hexec0 Hpmp0].
  assert (Hmie0 : ST.register_lookup r_mie s0 = sail_zero64).
  { now rewrite Hframe0 by reflexivity. }
  assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { rewrite Hword. apply bv_eq. vm_compute. reflexivity. }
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
  rewrite Hword in Hfetch_vm.
  assert (Hdecoded : decode32 wfi_base_word = Some I_WFI) by (vm_compute; reflexivity).
  rewrite Hdecoded in Hfetch_vm.
  destruct (update_mip_no_irq reject_effects s Hmip Hmsip Hsig_msip Hmtimer Hstce)
    as [tu Hu].
  destruct (dispatchInterrupt_quiescent_machine_runs base size s0 ram
    (ST.register_lookup sail_priv_reg s0) Hmie0) as [ti Hi].
  destruct (prevent_reentrance_breakpoint_runs_ram base size s0 ram
    (ST.register_lookup sail_priv_reg s0)) as [te He].
  pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hf.
  rewrite Hpc0 in Hf.
  destruct (Hf Hp0 Hr4 Halign Hclint0 Hsig0 Hhtif0 Hpma0 Hexec0 Hpmp0 Hlow) as [tf Hfetch].
  rewrite Hword in Hfetch.
  destruct (sail_run_hart_active_wfi base size s0 ram step_no false ti te tf
    (or_introl Hp0) Hi He Hfetch (R_hart_no_landing_pad _ _ Hrel0)) as [tb Hbody].
  set (info := active_base_instruction_info s0 wfi_base_word (ST.WFI tt) false).
  set (h_body := set_icache (set_tlb h (hart_tlb h)) ic).
  assert (Hrel_body : R_hart h_body s_body).
  { apply R_hart_set_translation_cache, R_hart_put_sail_nextpc, Hrel0. }
  assert (Hcy :
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_wfi_wait_state s_body info))
      (ST.register_lookup sail_priv_reg (sail_wfi_wait_state s_body info)) = ('b"0")).
  { unfold sail_wfi_wait_state, s_body, put_sail_nextpc.
    rewrite !register_lookup_set_other, !Hframe0 by reflexivity.
    exact (rb_cy_unfiltered _ _ Hbare). }
  assert (Hu_ram : sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    (Sail.update_mip tt) (s, ram) tt (s_irq, ram) tu).
  { apply use_standard_ram_handler, register_run_embeds_into_ram_reads. exact Hu. }
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { now apply (R_hart_active _ _ Hrel_irq). }
  destruct (wfi_entry_macro_preserves_R_hart cfg irqs mtime (ram_bus_step base size)
    (with_plain_ram_reads base size reject_effects) step_no exit_wait h ram
    (fetch32_txns ram pc) 4 wfi_base_word (hart_tlb h) ic s s_irq ram s_body ram info tu tb
    Hempty Hwait Hselect Hfetch_vm (or_introl Hmachine) Hnop Hbus Hu_ram Hactive
    (use_standard_ram_handler base size _ _ _ _ _ _ Hbody) Hrel_body Hcy) as (tr & Hvm & Hsail & Hfinal).
  exists (enter_wfi cfg h_body 4), (tick_clock_state (sail_wfi_wait_state s_body info)), tr.
  split; [exact Hvm |]. split; [exact Hsail |]. split; [exact Hfinal |].
  apply R_wfi_boundary_entry; [exact Hnop | apply bv_eq; vm_compute; reflexivity |].
  unfold s_body. rewrite sail_nextpc_put_nextpc, Hpc0.
  change (bv_add pc (Z_to_bv 64 4) = bv_add_Z pc 4).
  apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity.
Qed.
