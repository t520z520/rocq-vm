(** * Full hart relation after successful scalar retirement *)

From stdpp Require Import bitvector.definitions.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun PCBridge XRegBridge ClockBridge HartStateEquiv
  FenceEquiv PrivEquiv_MretSretMacro TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailPostlude.

Module ST := sail_riscv_types.

Open Scope Z_scope.

Theorem scalar_retire_to_hart_agrees h s_body :
  R_hart h s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  R_hart (retire_to h (sail_nextpc s_body))
    (tick_clock_state (successful_try_step_state s_body)).
Proof.
  intros Hbody Hcycle Hretire Htrigger.
  set (pc := sail_nextpc s_body).
  set (h_pc := set_pc h pc).
  set (s_pc := put_sail_pc s_body pc).
  set (inc_cy := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  set (inc_ir := negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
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
  change (R_hart (retire_to h pc) (SailPostlude.account_dispatch_state true s_pc)).
  apply (R_hart_bump_account_dispatch h_pc s_pc (retire_to h pc)
    true inc_cy inc_ir Hpc); try reflexivity.
  - unfold R_pc.
    rewrite SailPostlude.account_dispatch_preserves_pc.
    exact (R_hart_pc h_pc s_pc Hpc).
  - intro r.
    rewrite SailPostlude.account_dispatch_preserves_xread.
    exact (R_hart_xregs h_pc s_pc Hpc r).
  - exact Hcounter.
Qed.
