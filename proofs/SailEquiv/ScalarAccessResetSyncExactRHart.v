(** Concrete R_hart endpoint for the exact cold-reset ECALL/EBREAK slot. *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare
  ScalarAccessResetSyncEndpointFields ScalarAccessOrdinaryTrapState ScalarAccessMachineTrapState
  EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro ClockBridge PCBridge IrqEquivTrapBoundary ActualResetRHart HartStateEquiv SailBridge.

Open Scope Z_scope.

Theorem scalar_reset_sync_exact_endpoint_R_hart
    `{FO : FloatOps} filled body k :
  let h := set_icache (set_tlb scalar_board_reset_hart
    (hart_tlb scalar_board_reset_hart)) filled in
  let code := sync_instruction_cause k in
  let addr := sync_instruction_tval k (sail_pc body) in
  let core := sync_write_state body (sail_pc body) (Z_to_bv 6 code) addr in
  let committed := interrupt_try_step_state (put_sail_nextpc core (Z_to_bv 64 0)) in
  R_hart h body ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed)
    (ST.register_lookup sail_priv_reg committed) = ('b"0") ->
  R_hart (apply_trap h false code (sync_instruction_tval k (hart_pc scalar_board_reset_hart)))
    (tick_clock_state committed).
Proof.
  intros h code addr core committed Hbody Hclock.
  pose proof (R_hart_pc h body Hbody) as Hbody_pc.
  unfold R_pc in Hbody_pc.
  pose proof (eq_sym Hbody_pc) as Hpc.
  assert (Haddr : addr = sync_instruction_tval k (hart_pc h)).
  { unfold addr. now rewrite Hpc. }
  assert (Haddr0 : addr = sync_instruction_tval k (hart_pc scalar_board_reset_hart)).
  { unfold h in Haddr. exact Haddr. }
  assert (Hwait : hart_wait h = false).
  { unfold h, set_icache, set_tlb. exact (proj1 scalar_board_reset_hart_quiescent). }
  assert (Hpriv : hart_priv h = PrivM).
  { unfold h, set_icache, set_tlb. exact (proj2 (proj2 scalar_board_reset_hart_quiescent)). }
  assert (Hnondeleg : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code))%bool = false).
  { rewrite Hpriv. cbn. reflexivity. }
  assert (Hcode : 0 <= code < 64).
  { unfold code. destruct k; cbn [sync_instruction_cause]; lia. }
  assert (Hlegal : legalize_epc (hart_pc h) = hart_pc h).
  { unfold h, set_icache, set_tlb, scalar_board_reset_hart,
      ActualResetRHart.reset_pc, legalize_epc. apply bv_eq. vm_compute; reflexivity. }
  assert (Hsd : mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h)).
  { unfold h, set_icache, set_tlb, scalar_board_reset_hart,
      ActualResetRHart.reset_pc. apply bv_eq. vm_compute; reflexivity. }
  assert (H39 : bv_bit (csr_mstatus (hart_csr h)) 39 = false).
  { unfold h, set_icache, set_tlb, scalar_board_reset_hart,
      ActualResetRHart.reset_pc. vm_compute; reflexivity. }
  assert (H38 : bv_bit (csr_mstatus (hart_csr h)) 38 = false).
  { unfold h, set_icache, set_tlb, scalar_board_reset_hart,
      ActualResetRHart.reset_pc. vm_compute; reflexivity. }
  destruct (ScalarAccessOrdinaryTrapState.scalar_address_machine_trap_state h body code addr Hbody Hcode Hnondeleg
    Hlegal Hsd H39 H38) as (Hpriv_core & Hms_core & Hmc_core & Hme_core & Hmt_core).
  assert (Hdest : hart_pc (apply_trap h false code addr) = Z_to_bv 64 0).
  { rewrite Haddr0. unfold code. exact
      (proj1 (scalar_reset_sync_source_endpoint_fields filled k)). }
  rewrite <- Haddr0.
  unfold committed, core. rewrite <- Hdest.
  eapply scalar_machine_trap_clock_R_hart with
    (h := h) (s := body)
    (s_handler := sync_write_state body (sail_pc body) (Z_to_bv 6 code) addr)
    (code := code) (addr := addr).
  - exact Hbody.
  - exact Hwait.
  - exact Hnondeleg.
  - reflexivity.
  - exact Hpriv_core.
  - exact Hms_core.
  - exact Hmc_core.
  - exact Hme_core.
  - exact Hmt_core.
  - cbv zeta. rewrite Hdest. exact Hclock.
Qed.
