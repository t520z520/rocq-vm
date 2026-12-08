(** * Full hart retirement with an explicit retirement increment latch *)

From Stdlib Require Import ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun PCBridge XRegBridge ClockBridge HartStateEquiv
  FenceEquiv PrivEquiv_MretSretMacro TryStepSuccess
  ScalarAccessMachineCounterRead.
From RocqVMProofs.SailEquiv Require SailPostlude.

Module ST := sail_riscv_types.

Open Scope Z_scope.

Theorem scalar_retire_with_sampled_ir_hart_agrees h s_body (inc_ir : bool) :
  R_hart h s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    inc_ir ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  R_hart (set_csr (set_pc h (sail_nextpc s_body))
    (bump_counters_with (negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)) inc_ir (hart_csr h)))
    (tick_clock_state (successful_try_step_state s_body)).
Proof.
  intros Hbody Hcycle Hretire Htrigger.
  set (pc := sail_nextpc s_body).
  set (h_pc := set_pc h pc).
  set (s_pc := put_sail_pc s_body pc).
  set (inc_cy := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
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
  set (retired := set_csr h_pc (bump_counters_with inc_cy inc_ir (hart_csr h))).
  change (R_hart retired (SailPostlude.account_dispatch_state true s_pc)).
  apply (R_hart_bump_account_dispatch h_pc s_pc retired
    true inc_cy inc_ir Hpc); try reflexivity.
  - unfold R_pc.
    rewrite SailPostlude.account_dispatch_preserves_pc.
    exact (R_hart_pc h_pc s_pc Hpc).
  - intro r.
    rewrite SailPostlude.account_dispatch_preserves_xread.
    exact (R_hart_xregs h_pc s_pc Hpc r).
  - exact Hcounter.
Qed.


Definition scalar_machine_counter_write_inc_ir (instret : bool) (old_cs : CsrState) : bool :=
  if instret then false else negb (bv_bit (csr_mcountinhibit old_cs) 2).

Corollary scalar_machine_counter_write_retire_hart_agrees instret old_cs h s_body :
  R_hart h s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    scalar_machine_counter_write_inc_ir instret old_cs ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  R_hart (retire_csr_to old_cs (scalar_machine_counter_addr instret) true h (sail_nextpc s_body))
    (tick_clock_state (successful_try_step_state s_body)).
Proof.
  intros Hbody Hcycle Hretire Htrigger.
  pose proof (scalar_retire_with_sampled_ir_hart_agrees h s_body
    (scalar_machine_counter_write_inc_ir instret old_cs) Hbody Hcycle Hretire Htrigger) as Hfinal.
  destruct instret; exact Hfinal.
Qed.
