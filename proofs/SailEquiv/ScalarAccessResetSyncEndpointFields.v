(** Architectural endpoint fields for cold-reset Machine ECALL and EBREAK. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare SailBridge PCBridge
  ClockBridge IrqEquivTrapBoundary EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma reset_sync_zero_tval : MachineWord.zeros 64 = Z_to_bv 64 0.
Proof. apply bv_eq. reflexivity. Qed.

(** The fetched cache value is irrelevant to architectural trap fields. *)
Lemma scalar_reset_sync_source_endpoint_fields filled (k : MachineSyncInstruction) :
  let h := scalar_board_reset_hart in
  let trapped := apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
    false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) in
  hart_pc trapped = Z_to_bv 64 0 /\
  csr_mepc (hart_csr trapped) = hart_pc h /\
  csr_mcause (hart_csr trapped) = Z_to_bv 64 (sync_instruction_cause k) /\
  csr_mtval (hart_csr trapped) = sync_instruction_tval k (hart_pc h).
Proof.
  cbv zeta. destruct k; cbn [sync_instruction_cause sync_instruction_tval].
  - rewrite reset_sync_zero_tval.
    change (let h := scalar_board_reset_hart in
      let trapped := apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
        false 11 (Z_to_bv 64 0) in
      hart_pc trapped = Z_to_bv 64 0 /\
      csr_mepc (hart_csr trapped) = hart_pc h /\
      csr_mcause (hart_csr trapped) = Z_to_bv 64 11 /\
      csr_mtval (hart_csr trapped) = Z_to_bv 64 0).
    cbv zeta. repeat split; try (apply bv_eq; vm_compute; reflexivity); reflexivity.
  - change (let h := scalar_board_reset_hart in
      let trapped := apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
        false 3 (hart_pc h) in
      hart_pc trapped = Z_to_bv 64 0 /\
      csr_mepc (hart_csr trapped) = hart_pc h /\
      csr_mcause (hart_csr trapped) = Z_to_bv 64 3 /\
      csr_mtval (hart_csr trapped) = hart_pc h).
    cbv zeta. repeat split; try (apply bv_eq; vm_compute; reflexivity); reflexivity.
Qed.

(** Exact state endpoint after the selected trap handler vectors to zero and
    the macro applies its interrupt try-step and clock suffix. [body] and
    [pc] are explicit so this can be reused by the reset paired round. *)
Definition scalar_reset_sync_sail_endpoint (body : ST.regstate) (pc : word64)
    (k : MachineSyncInstruction) :=
  tick_clock_state (interrupt_try_step_state
    (put_sail_nextpc
      (sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
        (sync_instruction_tval k pc)) (Z_to_bv 64 0))).

Lemma scalar_reset_sync_sail_endpoint_fields body pc (k : MachineSyncInstruction) :
  sail_pc (scalar_reset_sync_sail_endpoint body pc k) = Z_to_bv 64 0 /\
  ST.register_lookup sail_mepc_reg (scalar_reset_sync_sail_endpoint body pc k) = pc /\
  ST.register_lookup sail_mcause_reg (scalar_reset_sync_sail_endpoint body pc k) =
    Z_to_bv 64 (sync_instruction_cause k) /\
  ST.register_lookup sail_mtval_reg (scalar_reset_sync_sail_endpoint body pc k) =
    sync_instruction_tval k pc.
Proof.
  unfold scalar_reset_sync_sail_endpoint.
  split.
  - unfold sail_pc, interrupt_try_step_state.
    rewrite tick_clock_lookup_other by reflexivity.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
    fold sail_pc. rewrite sail_pc_put_pc. apply sail_nextpc_put_nextpc.
  - split.
    + rewrite tick_clock_lookup_other by reflexivity.
      unfold interrupt_try_step_state.
      rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
      unfold put_sail_pc, put_sail_nextpc.
      rewrite !register_lookup_set_other by reflexivity.
      apply sync_write_state_mepc.
    + split.
      * rewrite tick_clock_lookup_other by reflexivity.
        unfold interrupt_try_step_state.
        rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
        unfold put_sail_pc, put_sail_nextpc.
        rewrite !register_lookup_set_other by reflexivity.
        rewrite sync_write_state_mcause, sync_post_mcause_eq.
        apply zero_extend6_64. destruct k; cbn [sync_instruction_cause]; lia.
      * rewrite tick_clock_lookup_other by reflexivity.
        unfold interrupt_try_step_state.
        rewrite SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
        unfold put_sail_pc, put_sail_nextpc.
        rewrite !register_lookup_set_other by reflexivity.
        apply sync_write_state_mtval.
Qed.
