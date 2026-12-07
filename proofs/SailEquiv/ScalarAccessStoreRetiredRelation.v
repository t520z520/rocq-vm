(** * Final source hart relation for scalar STORE retirement *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge FenceEquiv PCBridge
  ClockBridge HartStateEquiv TryStepSuccess ScalarAccessCounterGates
  ScalarAccessAlignedLoadFrameMacro ScalarAccessRetiredState.

Open Scope Z_scope.

Theorem scalar_store_retired_hart_relation h s_irq fetched translated tlb ic buffer final :
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb) ic in
  let pc := bv_add_Z (hart_pc h) 4 in
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  final = tick_clock_state (successful_try_step_state translated) ->
  R_hart (set_sbuf (retire_to (set_sbuf h_read buffer) pc) nil) final.
Proof.
  intros body h_read pc Hirq Hfetch Htranslate Hcycle Hretire ->.
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb ic Hirq Hfetch Htranslate)
    as (_ & _ & Hread & Hnext & Hframe).
  destruct (scalar_counter_gates_after_fetch_data (hart_csr h) s_irq translated
    (R_hart_counter_inhibit _ _ Hirq) Hcycle Hretire Hframe) as [Hcycle_body Hretire_body].
  pose proof (scalar_retire_to_hart_agrees h_read translated Hread Hcycle_body Hretire_body
    (R_hart_no_trigger_index _ _ Hread)) as Hresult.
  rewrite Hnext in Hresult. fold pc in Hresult.
  replace (set_sbuf (retire_to (set_sbuf h_read buffer) pc) nil) with (retire_to h_read pc).
  - exact Hresult.
  - assert (Hempty : hart_sbuf h_read = nil) by exact (R_hart_sbuf_nil _ _ Hread).
    destruct h_read; cbn in Hempty. now subst.
Qed.
