(** * Relational retirement after a body with its target PC installed *)
From SailStdpp Require Import Values.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  ClockBridge PCBridge XRegBridge TryStepSuccess PrivEquiv_MretSretMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

(** Exception returns and nonsequential bodies already establish the hart
    relation with respect to the committed target PC. Only retire accounting
    and the one clock tick remain, with the cycle filter at the new privilege. *)
Theorem scalar_committed_body_retires h body :
  let committed := put_sail_pc body (sail_nextpc body) in
  let after := set_csr h (bump_counters true (hart_csr h)) in
  R_hart h committed ->
  clock_gate body (ST.register_lookup sail_priv_reg body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  R_hart after (tick_clock_state (successful_try_step_state body)).
Proof.
  intros committed after Hrelated Hcycle Hretire Htrigger.
  assert (Hcycle' : clock_gate committed (ST.register_lookup sail_priv_reg committed) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold committed, put_sail_pc, clock_gate.
    rewrite !register_lookup_set_other by reflexivity. exact Hcycle. }
  assert (Hretire' : (true && ST.register_lookup sail_minstret_increment_reg committed)%bool =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold committed, put_sail_pc.
    rewrite register_lookup_set_other by reflexivity. exact Hretire. }
  assert (Htrigger' :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg committed = None).
  { unfold committed, put_sail_pc.
    now rewrite register_lookup_set_other by reflexivity. }
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees reject_effects true
    (negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0))
    (negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2))
    (hart_csr h) committed (R_hart_counters _ _ Hrelated) Hcycle' Hretire' Htrigger')
    as (trace & _ & Hcounters).
  change (R_hart after (SailPostlude.account_dispatch_state true committed)).
  eapply R_hart_bump_account_dispatch; try exact Hrelated; try reflexivity.
  - unfold R_pc.
    rewrite SailPostlude.account_dispatch_preserves_pc.
    exact (R_hart_pc _ _ Hrelated).
  - intro r. rewrite SailPostlude.account_dispatch_preserves_xread.
    exact (R_hart_xregs _ _ Hrelated r).
  - exact Hcounters.
Qed.
