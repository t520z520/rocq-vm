(** * Final source hart relation for a clocked scalar LOAD body *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv PCBridge
  XRegBridge ClockBridge HartStateEquiv TryStepSuccess ScalarAccessCounterGates
  ScalarAccessAlignedLoadFrameMacro ScalarAccessRetiredState ScalarAccessLoadState.

Open Scope Z_scope.

Theorem scalar_load_retired_hart_relation h s_irq fetched translated tlb ic rd value final :
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let written := sail_xwrite translated rd value in
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  final = tick_clock_state (successful_try_step_state written) ->
  R_hart (retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)) final.
Proof.
  intros body h_read written Hirq Hfetch Htranslate Hcycle Hretire ->.
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb ic Hirq Hfetch Htranslate)
    as (_ & _ & Hread & Hnext & Hframe).
  pose proof (R_hart_write_xreg h_read translated rd value Hread) as Hwritten.
  destruct (scalar_counter_gates_after_load_write (hart_csr h) s_irq translated rd value
    (R_hart_counter_inhibit _ _ Hirq) Hcycle Hretire Hframe) as [Hcycle_body Hretire_body].
  assert (Hcsr : hart_csr (write_xreg h_read rd value) = hart_csr h).
  { unfold h_read, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  pose proof (scalar_retire_to_hart_agrees (write_xreg h_read rd value) written Hwritten)
    as Hresult.
  rewrite Hcsr in Hresult.
  unfold written in Hresult.
  rewrite xwrite_preserves_sail_nextpc, Hnext in Hresult.
  apply Hresult; try assumption.
  exact (R_hart_no_trigger_index _ _ Hwritten).
Qed.
