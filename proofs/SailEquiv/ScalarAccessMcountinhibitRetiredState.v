(** * Full hart relation for CSR retirement with pre-write IR sampling *)

From Stdlib Require Import ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun PCBridge XRegBridge ClockBridge HartStateEquiv
  FenceEquiv PrivEquiv_MretSretMacro TryStepSuccess
  CounterCsrWrite ScalarAccessCounterGates ScalarAccessLoadState.
From RocqVMProofs.SailEquiv Require SailPostlude.

Module ST := sail_riscv_types.

Open Scope Z_scope.

Theorem scalar_mcountinhibit_retire_to_hart_agrees old_cs h s_body :
  R_hart h s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit old_cs) 2) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  R_hart (retire_csr_to old_cs (Z_to_bv 12 0x320) true h (sail_nextpc s_body))
    (tick_clock_state (successful_try_step_state s_body)).
Proof.
  intros Hbody Hcycle Hretire Htrigger.
  set (pc := sail_nextpc s_body).
  set (h_pc := set_pc h pc).
  set (s_pc := put_sail_pc s_body pc).
  set (inc_cy := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  set (inc_ir := negb (bv_bit (csr_mcountinhibit old_cs) 2)).
  assert (Hpc : R_hart h_pc s_pc).
  { change (R_hart (set_icache (set_tlb (set_pc h pc) (hart_tlb h))
      (hart_icache h)) (put_sail_pc s_body pc)).
    now apply R_hart_set_pc_tlb_icache. }
  assert (Hcycle_pc :
      clock_gate s_pc (ST.register_lookup sail_priv_reg s_pc) = inc_cy).
  { unfold clock_gate, s_pc.
    rewrite !sail_pc_put_lookup_other by (intro H; discriminate H).
    exact Hcycle. }
  assert (Hretire_pc :
      (true && ST.register_lookup sail_minstret_increment_reg s_pc)%bool = inc_ir).
  { unfold s_pc; cbn [andb].
    rewrite sail_pc_put_lookup_other by (intro H; discriminate H).
    exact Hretire. }
  assert (Htrigger_pc :
      ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_pc = None).
  { unfold s_pc.
    rewrite sail_pc_put_lookup_other by (intro H; discriminate H).
    exact Htrigger. }
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees reject_effects true
    inc_cy inc_ir (hart_csr h_pc) s_pc (R_hart_counters h_pc s_pc Hpc)
    Hcycle_pc Hretire_pc Htrigger_pc) as (tr & _ & Hcounter).
  change (R_hart (retire_csr_to old_cs (Z_to_bv 12 0x320) true h pc) (SailPostlude.account_dispatch_state true s_pc)).
  apply (R_hart_bump_account_dispatch h_pc s_pc (retire_csr_to old_cs (Z_to_bv 12 0x320) true h pc)
    true inc_cy inc_ir Hpc); try reflexivity.
  - unfold R_pc.
    rewrite SailPostlude.account_dispatch_preserves_pc.
    exact (R_hart_pc h_pc s_pc Hpc).
  - intro r.
    rewrite SailPostlude.account_dispatch_preserves_xread.
    exact (R_hart_xregs h_pc s_pc Hpc r).
  - exact Hcounter.
Qed.

Theorem scalar_mcountinhibit_write_counter_gates old_cs cs' s_irq initial rd (src old : word64) :
  let body := sail_xwrite (write_mcountinhibit_state initial src) rd old in
  R_counter_inhibit old_cs s_irq ->
  R_counter_inhibit cs' body ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  scalar_fetch_data_reg_frame (sample_retirement_state s_irq) initial ->
  clock_gate body (ST.register_lookup sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit cs') 0) /\
  ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit old_cs) 2).
Proof.
  intros body Hpre Hpost Hcy Hir Hframe. split.
  - apply clock_gate_agrees; [exact Hpost|].
    unfold body.
    rewrite (sail_xwrite_lookup_other_number _ rd old ST.mcyclecfg) by
      (cbn [ST.num_of_register_bitvector_64]; lia).
    rewrite (sail_xwrite_lookup_other_bucket _ rd old sail_priv_reg) by (intros; discriminate).
    unfold write_mcountinhibit_state.
    rewrite !register_lookup_set_other by reflexivity.
    rewrite !Hframe by discriminate.
    rewrite !sample_retirement_lookup_other by reflexivity.
    exact Hcy.
  - unfold body.
    rewrite (sail_xwrite_lookup_other_bucket _ rd old sail_minstret_increment_reg) by
      (intros; discriminate).
    unfold write_mcountinhibit_state.
    rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by discriminate.
    rewrite sample_retirement_latch.
    exact (retire_gate_agrees _ _ _ Hpre Hir).
Qed.

